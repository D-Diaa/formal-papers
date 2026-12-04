module

public import PaperLib.RingTheory.DifferenceRing.Simple

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Structure of Noetherian Inversive Simple Difference Rings

This module establishes the ascending-chain reflexivity theorem and the complete Chinese Remainder
decomposition of commutative Noetherian inversive simple difference rings over canonical ring
automorphisms `σ : R ≃+* R`, building on `PaperLib.RingTheory.DifferenceRing.Simple`:

- **Automatic reflexivity in Noetherian inversive difference rings**
  (`Ideal.IsDifference.isReflexiveDifference_of_isNoetherianRing`,
  `Ideal.IsDifference.comap_eq_self_of_isNoetherianRing`,
  `Ideal.IsDifference.map_eq_self_of_isNoetherianRing`):
  in any commutative Noetherian ring $A$ equipped with a ring automorphism $\alpha : A \simeq+* A$,
  stabilization of the ascending chain $\alpha^{-k}(J)$ forces every $\alpha$-difference ideal
  $J \subseteq A$ to satisfy $\alpha^{-1}(J) = J$ and $\alpha(J) = J$.
- **Transitive cyclic orbit on minimal prime ideals**
  (`RingHom.IsSimpleDifferenceRing.minimalPrimes_finite_and_nonempty`,
  `RingHom.IsSimpleDifferenceRing.minimalPrimePeriod`,
  `RingHom.IsSimpleDifferenceRing.minimalPrimeOrbit`,
  `RingHom.IsSimpleDifferenceRing.minimalPrimeOrbitEquiv`,
  `RingHom.IsSimpleDifferenceRing.pairwise_isCoprime_minimalPrimeOrbit`):
  for a commutative Noetherian simple difference ring $(R, \sigma)$ with automorphism $\sigma$,
  $\mathrm{Min}(R)$ is finite and nonempty, and $\sigma$ acts transitively on $\mathrm{Min}(R)$
  with minimal period $m \ge 1$, producing $m$ pairwise distinct and pairwise coprime minimal
  primes $P_i$ ($i \in \mathbb{Z}/m\mathbb{Z}$) with $P_{i+1} = \sigma^{-1}(P_i)$ and
  $\bigcap_i P_i = \bot$.
- **Chinese Remainder domain decomposition and $\sigma^m$-simplicity**
  (`RingHom.IsSimpleDifferenceRing.minimalPrimeQuotientEquiv`,
  `RingHom.IsSimpleDifferenceRing.isSimple_quotient_minimalPrimeOrbit`,
  `RingHom.IsSimpleDifferenceRing.exists_minimalPrime_decomposition`):
  $R$ is canonically isomorphic via $r \mapsto (r + P_i)_i$ to the finite product
  $\prod_{i \in \mathbb{Z}/m\mathbb{Z}} R / P_i$ of $m$ integral domains, each $P_i$ is
  $\sigma^m$-reflexive, and each factor $(R / P_i, \overline{\sigma^m})$ is an inversive simple
  difference integral domain.
- **Concrete examples and counterexamples**
  (`Pi.minimalPrimePeriod_cyclicShiftEquiv_rat_two`,
  `Pi.exists_minimalPrime_decomposition_cyclicShiftEquiv_rat_two`,
  `Ideal.isReflexiveDifference_span_artinSchreier_zmod_two`,
  `Ideal.noetherian_not_isReflexiveDifference_span_X_sq_polyRatSqEndo`):
  explicit period-$2$ decomposition of $\mathbb{Q}^{\mathbb{Z}/2\mathbb{Z}}$, Noetherian
  reflexivity of the proper nonzero Artin--Schreier ideal $(X^2 - X)$ in
  $(\mathbb{Z}/2\mathbb{Z})[X]$, and failure of Noetherian reflexivity on $\mathbb{Q}[X]$ when the
  endomorphism $X \mapsto X^2$ is not an automorphism.

## Main declarations

- `Ideal.IsDifference.isReflexiveDifference_of_isNoetherianRing`,
  `Ideal.IsDifference.comap_eq_self_of_isNoetherianRing`,
  `Ideal.IsDifference.map_eq_self_of_isNoetherianRing`: automatic reflexivity and invariance of
  difference ideals under automorphisms of commutative Noetherian rings.
- `RingHom.IsSimpleDifferenceRing.minimalPrimePeriod`,
  `RingHom.IsSimpleDifferenceRing.minimalPrimeOrbit`,
  `RingHom.IsSimpleDifferenceRing.minimalPrimeOrbitEquiv`: minimal prime orbit period $m \ge 1$,
  cyclic orbit $P : \mathbb{Z}/m\mathbb{Z} \to \mathrm{Ideal}\,R$, and bijection onto
  `minimalPrimes R`.
- `RingHom.IsSimpleDifferenceRing.minimalPrimeQuotientEquiv`,
  `RingHom.IsSimpleDifferenceRing.isSimple_quotient_minimalPrimeOrbit`,
  `RingHom.IsSimpleDifferenceRing.exists_minimalPrime_decomposition`: Chinese Remainder
  isomorphism onto $m$ integral domains and $\sigma^m$-simplicity of each quotient factor.
-/

public section

/-! ### Automatic reflexivity of difference ideals in Noetherian inversive rings -/

namespace Ideal

section NoetherianReflexive

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- In a commutative Noetherian ring $A$ equipped with a ring automorphism $\alpha : A \simeq+* A$,
every $\alpha$-difference ideal $J$ is automatically $\alpha$-reflexive. -/
theorem IsDifference.isReflexiveDifference_of_isNoetherianRing {α : A ≃+* A} {J : Ideal A}
    (hJ : J.IsDifference (α : A →+* A)) : J.IsReflexiveDifference (α : A →+* A) := by
  have hle : J ≤ J.comap (α : A →+* A) := Ideal.isDifference_iff_le_comap.mp hJ
  let chain : ℕ →o Ideal A :=
    { toFun := fun k ↦ J.comap ((α ^ k : A ≃+* A) : A →+* A)
      monotone' := monotone_nat_of_le_succ fun k a ha ↦ by
        rw [Ideal.mem_comap] at ha ⊢
        rw [pow_succ', RingHom.coe_coe, RingAut.mul_apply]
        exact hle ha }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr ‹_› chain
  have hstab : chain N = chain (N + 1) := hN (N + 1) (Nat.le_succ N)
  rw [Ideal.isReflexiveDifference_iff]
  refine fun a ↦ ⟨fun ha ↦ hJ.apply_mem ha, fun hαa ↦ ?_⟩
  let x : A := (α ^ N).symm a
  have hxN1 : x ∈ chain (N + 1) := by
    change ((α ^ (N + 1) : A ≃+* A) : A →+* A) x ∈ J
    rw [pow_succ', RingHom.coe_coe, RingAut.mul_apply]
    simpa only [x, RingHom.coe_coe, RingEquiv.apply_symm_apply] using hαa
  have hxN : x ∈ chain N := hstab.symm ▸ hxN1
  change ((α ^ N : A ≃+* A) : A →+* A) x ∈ J at hxN
  simpa only [x, RingHom.coe_coe, RingEquiv.apply_symm_apply] using hxN

/-- In a commutative Noetherian ring $A$ with automorphism $\alpha : A \simeq+* A$, every
$\alpha$-difference ideal $J$ satisfies $J.\mathrm{comap}\,\alpha = J$. -/
theorem IsDifference.comap_eq_self_of_isNoetherianRing {α : A ≃+* A} {J : Ideal A}
    (hJ : J.IsDifference (α : A →+* A)) : J.comap (α : A →+* A) = J :=
  Ideal.isReflexiveDifference_iff_comap_eq.mp hJ.isReflexiveDifference_of_isNoetherianRing

/-- In a commutative Noetherian ring $A$ with automorphism $\alpha : A \simeq+* A$, every
$\alpha$-difference ideal $J$ satisfies $J.\mathrm{map}\,\alpha = J$. -/
theorem IsDifference.map_eq_self_of_isNoetherianRing {α : A ≃+* A} {J : Ideal A}
    (hJ : J.IsDifference (α : A →+* A)) : J.map (α : A →+* A) = J := by
  have hcomap := hJ.comap_eq_self_of_isNoetherianRing
  calc
    J.map (α : A →+* A) = (J.comap (α : A →+* A)).map (α : A →+* A) := by
      conv_lhs => rw [← hcomap]
    _ = J := Ideal.map_comap_of_surjective (α : A →+* A) α.surjective J

end NoetherianReflexive

end Ideal

/-! ### Minimal prime orbit and Chinese Remainder decomposition -/

namespace RingHom

namespace IsSimpleDifferenceRing

section GeneralCommRing

variable {R : Type*} [CommRing R]

private lemma comap_mul_ringAut (P : Ideal R) (e₁ e₂ : R ≃+* R) :
    P.comap ((e₁ * e₂ : R ≃+* R) : R →+* R) =
      (P.comap (e₁ : R →+* R)).comap (e₂ : R →+* R) :=
  rfl

private lemma comap_ringEquiv_inj (e : R ≃+* R) {I J : Ideal R} :
    I.comap (e : R →+* R) = J.comap (e : R →+* R) ↔ I = J :=
  ⟨fun h ↦ by
    rw [← Ideal.map_comap_of_surjective (e : R →+* R) e.surjective I,
      ← Ideal.map_comap_of_surjective (e : R →+* R) e.surjective J, h],
   fun h ↦ h ▸ rfl⟩

private lemma comap_ringEquiv_mem_minimalPrimes {P : Ideal R} (e : R ≃+* R)
    (hP : P ∈ minimalPrimes R) : P.comap (e : R →+* R) ∈ minimalPrimes R := by
  have : P.IsPrime := hP.isPrime
  refine ⟨⟨Ideal.comap_isPrime (e : R →+* R) P, bot_le⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
  let Q' : Ideal R := Q.comap (e.symm : R →+* R)
  have hQ' : Q'.IsPrime := Ideal.comap_isPrime (e.symm : R →+* R) Q
  have hQ'P : Q' ≤ P := by
    intro x hx
    have hmem : e.symm x ∈ P.comap (e : R →+* R) := hQP hx
    simpa only [Ideal.mem_comap, RingHom.coe_coe, e.apply_symm_apply] using hmem
  have hPQ' : P ≤ Q' := hP.2 ⟨hQ', bot_le⟩ hQ'P
  intro y hy
  have hmem : e y ∈ Q' := hPQ' hy
  simpa only [Q', Ideal.mem_comap, RingHom.coe_coe, e.symm_apply_apply] using hmem

private lemma comap_pow_eq_iff_of_le (σ : R ≃+* R) {P : Ideal R} {a b : ℕ} (hab : a ≤ b) :
    P.comap ((σ ^ b : R ≃+* R) : R →+* R) = P.comap ((σ ^ a : R ≃+* R) : R →+* R) ↔
      P.comap ((σ ^ (b - a) : R ≃+* R) : R →+* R) = P := by
  conv_lhs => rw [← Nat.sub_add_cancel hab, pow_add, comap_mul_ringAut]
  exact comap_ringEquiv_inj (σ ^ a)

/-- Every commutative simple difference ring has at least one minimal prime ideal. -/
theorem minimalPrimes_nonempty {τ : R →+* R} (h : τ.IsSimpleDifferenceRing) :
    (minimalPrimes R).Nonempty := by
  have := h.nontrivial
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal R)) bot_ne_top
  exact ⟨P, hP⟩

private noncomputable def baseMinimalPrime {τ : R →+* R} (h : τ.IsSimpleDifferenceRing) :
    Ideal R :=
  h.minimalPrimes_nonempty.some

private lemma baseMinimalPrime_mem {τ : R →+* R} (h : τ.IsSimpleDifferenceRing) :
    baseMinimalPrime h ∈ minimalPrimes R :=
  h.minimalPrimes_nonempty.some_mem

private lemma map_finset_prod_ideal {S : Type*} [CommRing S] (φ : R →+* S) {ι : Type*}
    (s : Finset ι) (F : ι → Ideal R) :
    (∏ i ∈ s, F i).map φ = ∏ i ∈ s, (F i).map φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]

private lemma orbit_sup_eq_top_aux {σ : R ≃+* R} (h : (σ : R →+* R).IsSimpleDifferenceRing)
    {m : ℕ} [NeZero m] {P : ZMod m → Ideal R} (hmem : ∀ i, P i ∈ minimalPrimes R)
    (hinj : Function.Injective P)
    (hstep : ∀ i : ZMod m, P (i + 1) = (P i).comap (σ : R →+* R))
    {i₀ j₀ : ZMod m} (hij : i₀ ≠ j₀) :
    P i₀ ⊔ P j₀ = ⊤ := by
  set s : Finset (ZMod m × ZMod m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 with hs_def
  set cIdeal : Ideal R := ∏ p ∈ s, (P p.1 ⊔ P p.2) with hc_def
  have hmap_P : ∀ i : ZMod m, (P (i + 1)).map (σ : R →+* R) = P i := fun i ↦ by
    rw [hstep i]
    exact Ideal.map_comap_of_surjective (σ : R →+* R) σ.surjective (P i)
  have hc_diff : cIdeal.IsDifference (σ : R →+* R) := by
    rw [Ideal.isDifference_iff_map_le]
    have heq : cIdeal.map (σ : R →+* R) = cIdeal := by
      rw [hc_def, map_finset_prod_ideal]
      let shiftPair : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
        { toFun := fun p ↦ (p.1 - 1, p.2 - 1)
          invFun := fun p ↦ (p.1 + 1, p.2 + 1)
          left_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 1) (sub_add_cancel p.2 1)
          right_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 1) (add_sub_cancel_right p.2 1) }
      refine Finset.prod_equiv shiftPair (fun p ↦ ?_) (fun p _ ↦ ?_)
      · simp only [hs_def, Finset.mem_filter, Finset.mem_univ, true_and, shiftPair,
          Equiv.coe_fn_mk]
        exact ⟨fun hne hsub ↦ hne (sub_left_inj.mp hsub),
          fun hne h_eq ↦ hne (congrArg (· - 1) h_eq)⟩
      · simp only [shiftPair, Equiv.coe_fn_mk, Ideal.map_sup]
        have hp1 : P p.1 = P (p.1 - 1 + 1) := congrArg P (sub_add_cancel p.1 1).symm
        have hp2 : P p.2 = P (p.2 - 1 + 1) := congrArg P (sub_add_cancel p.2 1).symm
        rw [hp1, hp2, hmap_P, hmap_P]
    exact heq.le
  by_contra hne_top
  have hmem_s : (i₀, j₀) ∈ s := by
    rw [hs_def]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hc_le : cIdeal ≤ P i₀ ⊔ P j₀ := by
    rw [hc_def]
    exact Ideal.prod_le_inf.trans (Finset.inf_le hmem_s)
  have hc_ne_top : cIdeal ≠ ⊤ := fun htop ↦ hne_top (top_unique (htop ▸ hc_le))
  have hc_bot : cIdeal = ⊥ := h.eq_bot_of_ne_top hc_diff hc_ne_top
  have hprod_P0 : (∏ p ∈ s, (P p.1 ⊔ P p.2)) ≤ P 0 := by
    rw [← hc_def, hc_bot]
    exact bot_le
  obtain ⟨⟨i, j⟩, hij_mem, hsup_le⟩ :=
    (Ideal.IsPrime.prod_le (hmem 0).isPrime).mp hprod_P0
  have hij' : i ≠ j := by
    rw [hs_def] at hij_mem
    exact (Finset.mem_filter.mp hij_mem).2
  have hex_ne : ∃ k : ZMod m, k ≠ 0 ∧ P k ≤ P 0 := by
    by_cases hi0 : i = 0
    · refine ⟨j, fun hj0 ↦ hij' (hi0.trans hj0.symm), le_sup_right.trans hsup_le⟩
    · exact ⟨i, hi0, le_sup_left.trans hsup_le⟩
  obtain ⟨k, hk0, hPk0⟩ := hex_ne
  have hP0k : P 0 ≤ P k := (hmem 0).2 ⟨(hmem k).isPrime, bot_le⟩ hPk0
  exact hk0 (hinj (le_antisymm hPk0 hP0k))

end GeneralCommRing

section NoetherianStructure

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {σ : R ≃+* R}

/-- In a commutative Noetherian simple difference ring, the set of minimal prime ideals
`minimalPrimes R` is both finite and nonempty. -/
theorem minimalPrimes_finite_and_nonempty (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    (minimalPrimes R).Finite ∧ (minimalPrimes R).Nonempty :=
  ⟨minimalPrimes.finite_of_isNoetherianRing R, h.minimalPrimes_nonempty⟩

private lemma exists_pos_period (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    ∃ k : ℕ, 1 ≤ k ∧
      (baseMinimalPrime h).comap ((σ ^ k : R ≃+* R) : R →+* R) = baseMinimalPrime h := by
  have : _root_.Finite (minimalPrimes R) :=
    (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let orb : ℕ → minimalPrimes R := fun n ↦
    ⟨(baseMinimalPrime h).comap ((σ ^ n : R ≃+* R) : R →+* R),
      comap_ringEquiv_mem_minimalPrimes (σ ^ n) (baseMinimalPrime_mem h)⟩
  obtain ⟨a, b, hab_ne, hab_eq⟩ := _root_.Finite.exists_ne_map_eq_of_infinite orb
  have heq : (baseMinimalPrime h).comap ((σ ^ a : R ≃+* R) : R →+* R) =
      (baseMinimalPrime h).comap ((σ ^ b : R ≃+* R) : R →+* R) :=
    congrArg Subtype.val hab_eq
  rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact ⟨b - a, by omega, (comap_pow_eq_iff_of_le σ hlt.le).mp heq.symm⟩
  · exact ⟨a - b, by omega, (comap_pow_eq_iff_of_le σ hgt.le).mp heq⟩

/-- The minimal positive period $m \ge 1$ of the $\sigma$-orbit of a minimal prime ideal in a
commutative Noetherian inversive simple difference ring $(R, \sigma)$. -/
noncomputable def minimalPrimePeriod (h : (σ : R →+* R).IsSimpleDifferenceRing) : ℕ := by
  classical
  exact Nat.find (exists_pos_period h)

/-- The minimal prime orbit period $m$ satisfies $1 \le m$. -/
theorem minimalPrimePeriod_pos (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    1 ≤ h.minimalPrimePeriod := by
  unfold minimalPrimePeriod
  exact (Nat.find_spec (exists_pos_period h)).1

/-- `NeZero` instance for `RingHom.IsSimpleDifferenceRing.minimalPrimePeriod`, enabling finite
modular arithmetic on `ZMod h.minimalPrimePeriod`. -/
instance instNeZeroMinimalPrimePeriod (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    NeZero h.minimalPrimePeriod :=
  ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one h.minimalPrimePeriod_pos)⟩

private lemma comap_pow_minimalPrimePeriod (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    (baseMinimalPrime h).comap ((σ ^ h.minimalPrimePeriod : R ≃+* R) : R →+* R) =
      baseMinimalPrime h := by
  unfold minimalPrimePeriod
  exact (Nat.find_spec (exists_pos_period h)).2

private lemma comap_pow_ne_of_lt_minimalPrimePeriod (h : (σ : R →+* R).IsSimpleDifferenceRing)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < h.minimalPrimePeriod) :
    (baseMinimalPrime h).comap ((σ ^ k : R ≃+* R) : R →+* R) ≠ baseMinimalPrime h := by
  intro heq
  unfold minimalPrimePeriod at hkm
  exact Nat.find_min (exists_pos_period h) hkm ⟨hk1, heq⟩

private lemma comap_pow_mod_minimalPrimePeriod (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (n : ℕ) :
    (baseMinimalPrime h).comap ((σ ^ (n % h.minimalPrimePeriod) : R ≃+* R) : R →+* R) =
      (baseMinimalPrime h).comap ((σ ^ n : R ≃+* R) : R →+* R) := by
  have hadd : ∀ r q : ℕ,
      (baseMinimalPrime h).comap
          ((σ ^ (r + h.minimalPrimePeriod * q) : R ≃+* R) : R →+* R) =
        (baseMinimalPrime h).comap ((σ ^ r : R ≃+* R) : R →+* R) := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
      have hexp : r + h.minimalPrimePeriod * (q + 1) =
          h.minimalPrimePeriod + (r + h.minimalPrimePeriod * q) := by ring
      rw [hexp, pow_add, comap_mul_ringAut, comap_pow_minimalPrimePeriod, ih]
  have hdiv := (Nat.mod_add_div n h.minimalPrimePeriod).symm
  conv_rhs => rw [hdiv]
  exact (hadd (n % h.minimalPrimePeriod) (n / h.minimalPrimePeriod)).symm

/-- The $\mathbb{Z}/m\mathbb{Z}$-indexed family of minimal prime ideals $P_i = \sigma^{-i}(P_0)$
in a commutative Noetherian inversive simple difference ring $(R, \sigma)$. -/
noncomputable def minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) : Ideal R :=
  (baseMinimalPrime h).comap ((σ ^ i.val : R ≃+* R) : R →+* R)

private lemma minimalPrimeOrbit_eq_base (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    h.minimalPrimeOrbit i = (baseMinimalPrime h).comap ((σ ^ i.val : R ≃+* R) : R →+* R) :=
  rfl

/-- Characterization of `RingHom.IsSimpleDifferenceRing.minimalPrimeOrbit` by contraction of the
base minimal prime `h.minimalPrimeOrbit 0` along $\sigma^{i.\mathrm{val}}$. -/
theorem minimalPrimeOrbit_def (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    h.minimalPrimeOrbit i =
      (h.minimalPrimeOrbit 0).comap ((σ ^ i.val : R ≃+* R) : R →+* R) := by
  rw [minimalPrimeOrbit_eq_base, minimalPrimeOrbit_eq_base, ZMod.val_zero, pow_zero]
  rfl

private lemma minimalPrimeOrbit_natCast (h : (σ : R →+* R).IsSimpleDifferenceRing) (n : ℕ) :
    h.minimalPrimeOrbit (n : ZMod h.minimalPrimePeriod) =
      (baseMinimalPrime h).comap ((σ ^ n : R ≃+* R) : R →+* R) := by
  rw [minimalPrimeOrbit_eq_base, ZMod.val_natCast, comap_pow_mod_minimalPrimePeriod]

/-- Every ideal $P_i$ in `minimalPrimeOrbit` is a minimal prime ideal of $R$. -/
theorem minimalPrimeOrbit_mem (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) : h.minimalPrimeOrbit i ∈ minimalPrimes R :=
  comap_ringEquiv_mem_minimalPrimes (σ ^ i.val) (baseMinimalPrime_mem h)

/-- Every ideal $P_i$ in `minimalPrimeOrbit` is prime. -/
instance instIsPrimeMinimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) : (h.minimalPrimeOrbit i).IsPrime :=
  (h.minimalPrimeOrbit_mem i).isPrime

/-- Every quotient $R / P_i$ along `minimalPrimeOrbit` is an integral domain. -/
theorem isDomain_quotient_minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) : IsDomain (R ⧸ h.minimalPrimeOrbit i) :=
  inferInstance

/-- The minimal primes $P_i$ ($i \in \mathbb{Z}/m\mathbb{Z}$) in `minimalPrimeOrbit` are pairwise
distinct. -/
theorem injective_minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    Function.Injective h.minimalPrimeOrbit := by
  intro i j hij
  by_contra hne
  have hval_ne : i.val ≠ j.val := fun hv ↦ hne (ZMod.val_injective h.minimalPrimePeriod hv)
  have hi_lt : i.val < h.minimalPrimePeriod := ZMod.val_lt i
  have hj_lt : j.val < h.minimalPrimePeriod := ZMod.val_lt j
  rw [minimalPrimeOrbit_eq_base, minimalPrimeOrbit_eq_base] at hij
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hper : (baseMinimalPrime h).comap ((σ ^ (j.val - i.val) : R ≃+* R) : R →+* R) =
        baseMinimalPrime h :=
      (comap_pow_eq_iff_of_le σ hlt.le).mp hij.symm
    exact comap_pow_ne_of_lt_minimalPrimePeriod h (by omega) (by omega) hper
  · have hper : (baseMinimalPrime h).comap ((σ ^ (i.val - j.val) : R ≃+* R) : R →+* R) =
        baseMinimalPrime h :=
      (comap_pow_eq_iff_of_le σ hgt.le).mp hij
    exact comap_pow_ne_of_lt_minimalPrimePeriod h (by omega) (by omega) hper

/-- Shifting the orbit index by $k \in \mathbb{N}$ contracts $P_i$ along $\sigma^k$:
$P_{i+k} = (\sigma^k)^{-1}(P_i)$. -/
theorem minimalPrimeOrbit_add_natCast (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) (k : ℕ) :
    h.minimalPrimeOrbit (i + k) =
      (h.minimalPrimeOrbit i).comap ((σ ^ k : R ≃+* R) : R →+* R) := by
  have hi : (i.val : ZMod h.minimalPrimePeriod) = i := ZMod.natCast_zmod_val i
  conv_lhs => rw [← hi, ← Nat.cast_add]
  rw [minimalPrimeOrbit_natCast, minimalPrimeOrbit_eq_base, pow_add, comap_mul_ringAut]

/-- Cyclic shift equivariance of `minimalPrimeOrbit`: $P_{i+1} = \sigma^{-1}(P_i)$ for all
$i \in \mathbb{Z}/m\mathbb{Z}$. -/
theorem minimalPrimeOrbit_add_one (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    h.minimalPrimeOrbit (i + 1) = (h.minimalPrimeOrbit i).comap (σ : R →+* R) := by
  simpa only [Nat.cast_one, pow_one] using h.minimalPrimeOrbit_add_natCast i 1

/-- The intersection $\bigcap_{i \in \mathbb{Z}/m\mathbb{Z}} P_i$ of the minimal prime orbit equals
the zero ideal $\bot$. -/
theorem iInf_minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    (⨅ i : ZMod h.minimalPrimePeriod, h.minimalPrimeOrbit i) = ⊥ := by
  have hdiff :
      (⨅ i : ZMod h.minimalPrimePeriod, h.minimalPrimeOrbit i).IsDifference (σ : R →+* R) := by
    rw [Ideal.isDifference_iff]
    intro a ha
    rw [Submodule.mem_iInf] at ha ⊢
    intro i
    have ha1 := ha (i + 1)
    rw [h.minimalPrimeOrbit_add_one i, Ideal.mem_comap] at ha1
    exact ha1
  have hne_top : (⨅ i : ZMod h.minimalPrimePeriod, h.minimalPrimeOrbit i) ≠ ⊤ := by
    intro htop
    have h0 : h.minimalPrimeOrbit 0 = ⊤ :=
      top_unique (htop ▸ iInf_le h.minimalPrimeOrbit 0)
    exact (h.instIsPrimeMinimalPrimeOrbit 0).ne_top h0
  exact h.eq_bot_of_ne_top hdiff hne_top

/-- The orbit $\{P_i \mid i \in \mathbb{Z}/m\mathbb{Z}\}$ exhausts the entire set `minimalPrimes R`
of minimal prime ideals of $R$. -/
theorem range_minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    Set.range h.minimalPrimeOrbit = minimalPrimes R := by
  refine Set.Subset.antisymm ?_ fun Q hQ ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact h.minimalPrimeOrbit_mem i
  · have hprod_le :
        (∏ i : ZMod h.minimalPrimePeriod, h.minimalPrimeOrbit i) ≤ Q := by
      calc
        (∏ i : ZMod h.minimalPrimePeriod, h.minimalPrimeOrbit i) ≤
            (Finset.univ : Finset (ZMod h.minimalPrimePeriod)).inf h.minimalPrimeOrbit :=
          Ideal.prod_le_inf
        _ = ⨅ i : ZMod h.minimalPrimePeriod, h.minimalPrimeOrbit i := Finset.inf_univ_eq_iInf _
        _ = ⊥ := h.iInf_minimalPrimeOrbit
        _ ≤ Q := bot_le
    obtain ⟨i, _, hiQ⟩ := (Ideal.IsPrime.prod_le hQ.isPrime).mp hprod_le
    have hQi : Q ≤ h.minimalPrimeOrbit i :=
      hQ.2 ⟨h.instIsPrimeMinimalPrimeOrbit i, bot_le⟩ hiQ
    exact ⟨i, le_antisymm hiQ hQi⟩

/-- Explicit bijection `ZMod h.minimalPrimePeriod ≃ minimalPrimes R` induced by
`minimalPrimeOrbit`. -/
@[expose] noncomputable def minimalPrimeOrbitEquiv
    (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    ZMod h.minimalPrimePeriod ≃ minimalPrimes R :=
  Equiv.ofBijective (fun i ↦ ⟨h.minimalPrimeOrbit i, h.minimalPrimeOrbit_mem i⟩)
    ⟨fun _ _ hij ↦ h.injective_minimalPrimeOrbit (congrArg Subtype.val hij),
     fun ⟨Q, hQ⟩ ↦ by
       rw [← h.range_minimalPrimeOrbit] at hQ
       obtain ⟨i, rfl⟩ := hQ
       exact ⟨i, rfl⟩⟩

/-- Pointwise evaluation formula for `RingHom.IsSimpleDifferenceRing.minimalPrimeOrbitEquiv`. -/
theorem minimalPrimeOrbitEquiv_def (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    h.minimalPrimeOrbitEquiv i = ⟨h.minimalPrimeOrbit i, h.minimalPrimeOrbit_mem i⟩ :=
  rfl

@[simp, grind =]
theorem minimalPrimeOrbitEquiv_apply_coe (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    (h.minimalPrimeOrbitEquiv i : Ideal R) = h.minimalPrimeOrbit i :=
  rfl

/-- Distinct minimal primes $P_i, P_j$ ($i \ne j$) in `minimalPrimeOrbit` are comaximal
($P_i \sqcup P_j = \top$). -/
theorem minimalPrimeOrbit_sup_eq_top (h : (σ : R →+* R).IsSimpleDifferenceRing)
    {i₀ j₀ : ZMod h.minimalPrimePeriod} (hij : i₀ ≠ j₀) :
    h.minimalPrimeOrbit i₀ ⊔ h.minimalPrimeOrbit j₀ = ⊤ :=
  orbit_sup_eq_top_aux h h.minimalPrimeOrbit_mem h.injective_minimalPrimeOrbit
    h.minimalPrimeOrbit_add_one hij

/-- The minimal prime ideals $P_i$ ($i \in \mathbb{Z}/m\mathbb{Z}$) in `minimalPrimeOrbit` are
pairwise coprime. -/
theorem pairwise_isCoprime_minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    Pairwise (Function.onFun IsCoprime h.minimalPrimeOrbit) :=
  fun _ _ hij ↦ Ideal.isCoprime_iff_sup_eq.mpr (h.minimalPrimeOrbit_sup_eq_top hij)

/-- Canonical Chinese Remainder ring isomorphism
$R \xrightarrow{\sim} \prod_{i \in \mathbb{Z}/m\mathbb{Z}} R / P_i$ decomposing a commutative
Noetherian inversive simple difference ring into a finite product of $m$ integral domains. -/
@[expose] noncomputable def minimalPrimeQuotientEquiv
    (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    R ≃+* ∀ i : ZMod h.minimalPrimePeriod, R ⧸ h.minimalPrimeOrbit i :=
  ((RingEquiv.quotientBot R).symm.trans
    (Ideal.quotEquivOfEq h.iInf_minimalPrimeOrbit.symm)).trans
    (Ideal.quotientInfRingEquivPiQuotient h.minimalPrimeOrbit
      h.pairwise_isCoprime_minimalPrimeOrbit)

/-- Definitional equality for `RingHom.IsSimpleDifferenceRing.minimalPrimeQuotientEquiv`. -/
theorem minimalPrimeQuotientEquiv_def (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    h.minimalPrimeQuotientEquiv =
      ((RingEquiv.quotientBot R).symm.trans
        (Ideal.quotEquivOfEq h.iInf_minimalPrimeOrbit.symm)).trans
        (Ideal.quotientInfRingEquivPiQuotient h.minimalPrimeOrbit
          h.pairwise_isCoprime_minimalPrimeOrbit) :=
  rfl

@[simp, grind =]
theorem minimalPrimeQuotientEquiv_apply (h : (σ : R →+* R).IsSimpleDifferenceRing) (r : R)
    (i : ZMod h.minimalPrimePeriod) :
    h.minimalPrimeQuotientEquiv r i = Ideal.Quotient.mk (h.minimalPrimeOrbit i) r :=
  rfl

/-- Every minimal prime $P_i$ in `minimalPrimeOrbit` is a reflexive difference ideal with respect
to the $m$-th power automorphism $\sigma^m$. -/
theorem isReflexiveDifference_minimalPrimeOrbit_pow (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    (h.minimalPrimeOrbit i).IsReflexiveDifference
      ((σ ^ h.minimalPrimePeriod : R ≃+* R) : R →+* R) := by
  rw [Ideal.isReflexiveDifference_iff_comap_eq, ← h.minimalPrimeOrbit_add_natCast]
  simp

/-- Every minimal prime $P_i$ in `minimalPrimeOrbit` is a $\sigma^m$-difference ideal. -/
theorem isDifference_minimalPrimeOrbit_pow (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    (h.minimalPrimeOrbit i).IsDifference
      ((σ ^ h.minimalPrimePeriod : R ≃+* R) : R →+* R) :=
  (h.isReflexiveDifference_minimalPrimeOrbit_pow i).isDifference

private lemma isMaximalDifference_orbit_pow_aux (h : (σ : R →+* R).IsSimpleDifferenceRing)
    {m : ℕ} (hm_pos : 1 ≤ m) {P : ZMod m → Ideal R}
    (hprime : ∀ i, (P i).IsPrime)
    (hcop_pair : Pairwise (Function.onFun IsCoprime P))
    (hadd_nat : ∀ (i : ZMod m) (k : ℕ), P (i + k) = (P i).comap ((σ ^ k : R ≃+* R) : R →+* R))
    (hdiff_pow : ∀ i, (P i).IsDifference ((σ ^ m : R ≃+* R) : R →+* R))
    (i₀ : ZMod m) :
    (P i₀).IsMaximalDifference ((σ ^ m : R ≃+* R) : R →+* R) := by
  rw [Ideal.isMaximalDifference_iff]
  refine ⟨(hprime i₀).ne_top, hdiff_pow i₀, fun J hJ hlt ↦ ?_⟩
  by_contra hJtop
  have hJ_fixed : J.comap ((σ ^ m : R ≃+* R) : R →+* R) = J :=
    hJ.comap_eq_self_of_isNoetherianRing
  let Jc : ℕ → Ideal R := fun k ↦ J.comap ((σ ^ k : R ≃+* R) : R →+* R)
  have hJc_zero : Jc 0 = J := by
    ext x
    simp [Jc]
  have hJc_m : Jc m = J := hJ_fixed
  have hJc_succ : ∀ k : ℕ, (Jc k).comap (σ : R →+* R) = Jc (k + 1) := fun k ↦ by
    ext x
    simp only [Jc, Ideal.mem_comap, RingHom.coe_coe, pow_succ, RingAut.mul_apply]
  have hP_le_Jc : ∀ k : ℕ, P (i₀ + k) ≤ Jc k := fun k ↦ by
    rw [hadd_nat i₀ k]
    exact Ideal.comap_mono hlt.le
  set K : Ideal R := ⨅ k ∈ Finset.range m, Jc k with hK_def
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm_pos
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm0
  have hK_le_J : K ≤ J := hJc_zero ▸ biInf_le Jc h0_mem
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ hJtop (top_unique (htop ▸ hK_le_J))
  have hK_diff : K.IsDifference (σ : R →+* R) := by
    rw [Ideal.isDifference_iff]
    intro a ha
    rw [hK_def] at ha ⊢
    simp only [Submodule.mem_iInf, Finset.mem_range] at ha ⊢
    intro k hk
    change a ∈ (Jc k).comap (σ : R →+* R)
    rw [hJc_succ]
    rcases lt_or_eq_of_le (by omega : k + 1 ≤ m) with hk1 | hk_eq
    · exact ha (k + 1) hk1
    · rw [hk_eq, hJc_m, ← hJc_zero]
      exact ha 0 hm0
  have hK_bot : K = ⊥ := h.eq_bot_of_ne_top hK_diff hK_ne_top
  set s : Finset ℕ := (Finset.range m).erase 0 with hs_def
  set L : Ideal R := ⨅ k ∈ s, Jc k with hL_def
  have hJL_eq_K : J ⊓ L = K := by
    have hins : insert 0 s = Finset.range m := by
      rw [hs_def]
      exact Finset.insert_erase h0_mem
    calc
      J ⊓ L = Jc 0 ⊓ (⨅ k ∈ s, Jc k) := by rw [hJc_zero, hL_def]
      _ = ⨅ k ∈ insert 0 s, Jc k := (Finset.iInf_insert 0 s Jc).symm
      _ = K := by rw [hins, hK_def]
  have hcop_L : IsCoprime (P i₀) L := by
    rw [hL_def]
    refine Ideal.isCoprime_biInf fun k hk ↦ ?_
    rw [hs_def] at hk
    have hk_ne0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_lt : k < m := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hcast_ne0 : (k : ZMod m) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ZMod.val_zero] at hv
      exact hk_ne0 hv
    have hi_ne : i₀ ≠ i₀ + (k : ZMod m) := fun heq ↦
      hcast_ne0 (left_eq_add.mp heq)
    have hcop_P : IsCoprime (P i₀) (P (i₀ + k)) := hcop_pair hi_ne
    rw [Ideal.isCoprime_iff_sup_eq] at hcop_P ⊢
    exact top_unique (hcop_P ▸ sup_le_sup_left (hP_le_Jc k) (P i₀))
  obtain ⟨p, hp, w, hw, hpw⟩ := Ideal.isCoprime_iff_exists.mp hcop_L
  have hJ_le_P : J ≤ P i₀ := by
    intro x hx
    have hxw_mem : x * w ∈ J ⊓ L := ⟨J.mul_mem_right w hx, L.mul_mem_left x hw⟩
    rw [hJL_eq_K, hK_bot, Ideal.mem_bot] at hxw_mem
    have hx_eq : x = x * p := by
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * (p + w) := by rw [← hpw]
        _ = x * p + x * w := mul_add x p w
        _ = x * p := by rw [hxw_mem, add_zero]
    rw [hx_eq]
    exact (P i₀).mul_mem_left x hp
  exact hlt.not_ge hJ_le_P

/-- Every minimal prime $P_{i_0}$ in `minimalPrimeOrbit` is a maximal difference ideal with respect
to $\sigma^m$. -/
theorem isMaximalDifference_minimalPrimeOrbit_pow (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i₀ : ZMod h.minimalPrimePeriod) :
    (h.minimalPrimeOrbit i₀).IsMaximalDifference
      ((σ ^ h.minimalPrimePeriod : R ≃+* R) : R →+* R) :=
  isMaximalDifference_orbit_pow_aux h h.minimalPrimePeriod_pos h.instIsPrimeMinimalPrimeOrbit
    h.pairwise_isCoprime_minimalPrimeOrbit h.minimalPrimeOrbit_add_natCast
    h.isDifference_minimalPrimeOrbit_pow i₀

/-- On each domain factor $R / P_i$, the induced $\sigma^m$-endomorphism is inversive. -/
theorem isInversive_quotient_minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    (Ideal.Quotient.differenceEndo ((σ ^ h.minimalPrimePeriod : R ≃+* R) : R →+* R)
      (h.isDifference_minimalPrimeOrbit_pow i)).IsInversive :=
  Ideal.Quotient.isInversive_differenceEndo_of_surjective
    (h.isDifference_minimalPrimeOrbit_pow i) (σ ^ h.minimalPrimePeriod).surjective
    (h.isReflexiveDifference_minimalPrimeOrbit_pow i)

/-- On each domain factor $R / P_i$, the induced $\sigma^m$-difference ring
$(R / P_i, \overline{\sigma^m})$ is a simple difference integral domain. -/
theorem isSimple_quotient_minimalPrimeOrbit (h : (σ : R →+* R).IsSimpleDifferenceRing)
    (i : ZMod h.minimalPrimePeriod) :
    (Ideal.Quotient.differenceEndo ((σ ^ h.minimalPrimePeriod : R ≃+* R) : R →+* R)
      (h.isDifference_minimalPrimeOrbit_pow i)).IsSimpleDifferenceRing :=
  (Ideal.Quotient.isSimpleDifferenceRing_differenceEndo_iff
    (h.isDifference_minimalPrimeOrbit_pow i)).mpr (h.isMaximalDifference_minimalPrimeOrbit_pow i)

/-- Complete structure theorem for commutative Noetherian inversive simple difference rings:
there exist $m \ge 1$, pairwise distinct and pairwise coprime minimal primes $P_i \subseteq R$
($i \in \mathbb{Z}/m\mathbb{Z}$) satisfying $P_{i+1} = \sigma^{-1}(P_i)$, $\bigcap_i P_i = \bot$,
and $\mathrm{range}(P) = \mathrm{Min}(R)$, together with a Chinese Remainder ring isomorphism
$R \simeq+* \prod_i R / P_i$ onto $m$ integral domains, each of which is $\sigma^m$-reflexive and
forms an inversive simple difference integral domain under $\overline{\sigma^m}$. -/
theorem exists_minimalPrime_decomposition (h : (σ : R →+* R).IsSimpleDifferenceRing) :
    ∃ (m : ℕ) (P : ZMod m → Ideal R) (e : R ≃+* ∀ i : ZMod m, R ⧸ P i),
      1 ≤ m ∧
      (∀ i : ZMod m, P i ∈ minimalPrimes R) ∧
      Function.Injective P ∧
      Pairwise (Function.onFun IsCoprime P) ∧
      (∀ i : ZMod m, P (i + 1) = (P i).comap (σ : R →+* R)) ∧
      (⨅ i : ZMod m, P i) = ⊥ ∧
      Set.range P = minimalPrimes R ∧
      (∀ (r : R) (i : ZMod m), e r i = Ideal.Quotient.mk (P i) r) ∧
      (∀ i : ZMod m, IsDomain (R ⧸ P i)) ∧
      ∃ hdiff : ∀ i : ZMod m, (P i).IsDifference ((σ ^ m : R ≃+* R) : R →+* R),
        (∀ i : ZMod m, (P i).IsReflexiveDifference ((σ ^ m : R ≃+* R) : R →+* R)) ∧
        (∀ i : ZMod m,
          (Ideal.Quotient.differenceEndo ((σ ^ m : R ≃+* R) : R →+* R) (hdiff i)).IsInversive) ∧
        (∀ i : ZMod m,
          (Ideal.Quotient.differenceEndo ((σ ^ m : R ≃+* R) : R →+* R)
            (hdiff i)).IsSimpleDifferenceRing) :=
  ⟨h.minimalPrimePeriod, h.minimalPrimeOrbit, h.minimalPrimeQuotientEquiv,
    h.minimalPrimePeriod_pos, h.minimalPrimeOrbit_mem, h.injective_minimalPrimeOrbit,
    h.pairwise_isCoprime_minimalPrimeOrbit, h.minimalPrimeOrbit_add_one,
    h.iInf_minimalPrimeOrbit, h.range_minimalPrimeOrbit, h.minimalPrimeQuotientEquiv_apply,
    h.isDomain_quotient_minimalPrimeOrbit, h.isDifference_minimalPrimeOrbit_pow,
    h.isReflexiveDifference_minimalPrimeOrbit_pow, h.isInversive_quotient_minimalPrimeOrbit,
    h.isSimple_quotient_minimalPrimeOrbit⟩

end NoetherianStructure

end IsSimpleDifferenceRing

end RingHom

/-! ### Concrete examples and counterexamples -/

section ConcreteWitnesses

/-- Concrete minimal-prime period computation: the two-factor cyclic-shift difference ring
$(\mathbb{Q}^{\mathbb{Z}/2\mathbb{Z}}, \tau_{\mathrm{cyc}})$ has minimal prime orbit period
$m = 2$. -/
theorem Pi.minimalPrimePeriod_cyclicShiftEquiv_rat_two :
    (Pi.isSimpleDifferenceRing_cyclicShiftEquiv ℚ 2).minimalPrimePeriod = 2 := by
  let h := Pi.isSimpleDifferenceRing_cyclicShiftEquiv ℚ 2
  have hm_pos : 1 ≤ h.minimalPrimePeriod := h.minimalPrimePeriod_pos
  have hsq : (Pi.cyclicShiftEquiv ℚ 2 ^ 2 : (ZMod 2 → ℚ) ≃+* (ZMod 2 → ℚ)) =
      RingEquiv.refl (ZMod 2 → ℚ) := by
    ext f i
    rw [sq, RingAut.mul_apply, Pi.cyclicShiftEquiv_apply, Pi.cyclicShiftEquiv_apply,
      RingEquiv.refl_apply, add_assoc]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, add_zero]
  have horb2 : h.minimalPrimeOrbit (0 + (2 : ℕ)) = h.minimalPrimeOrbit 0 := by
    rw [h.minimalPrimeOrbit_add_natCast 0 2, hsq]
    ext f
    simp
  have hcast2 : ((2 : ℕ) : ZMod h.minimalPrimePeriod) = 0 := by
    simpa only [zero_add] using h.injective_minimalPrimeOrbit horb2
  have hdvd : h.minimalPrimePeriod ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 h.minimalPrimePeriod).mp hcast2
  have hm_le : h.minimalPrimePeriod ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hm_ne_one : h.minimalPrimePeriod ≠ 1 := by
    intro hm1
    have hall0 : ∀ i : ZMod h.minimalPrimePeriod, i = 0 := fun i ↦ by
      apply ZMod.val_injective
      have hlt : i.val < h.minimalPrimePeriod := ZMod.val_lt i
      rw [ZMod.val_zero]
      omega
    have hP0_bot : h.minimalPrimeOrbit 0 = ⊥ := by
      refine le_bot_iff.mp ?_
      rw [← h.iInf_minimalPrimeOrbit]
      exact le_iInf fun i ↦ (hall0 i) ▸ le_rfl
    let e₀ : ZMod 2 → ℚ := Pi.single 0 1
    let e₁ : ZMod 2 → ℚ := Pi.single 1 1
    have hmul : e₀ * e₁ = 0 := by
      ext j
      by_cases hj : j = 0
      · subst hj
        simp [e₀, e₁]
      · simp [e₀, Pi.single_eq_of_ne hj]
    have hmem0 : e₀ * e₁ ∈ h.minimalPrimeOrbit 0 := by
      rw [hP0_bot, Ideal.mem_bot]
      exact hmul
    rcases (h.instIsPrimeMinimalPrimeOrbit 0).mem_or_mem hmem0 with he0 | he1
    · rw [hP0_bot, Ideal.mem_bot] at he0
      have h1 : e₀ 0 = 0 := congrFun he0 0
      simp [e₀] at h1
    · rw [hP0_bot, Ideal.mem_bot] at he1
      have h1 : e₁ 1 = 0 := congrFun he1 1
      simp [e₁] at h1
  change h.minimalPrimePeriod = 2
  omega

/-- Concrete non-domain example for `exists_minimalPrime_decomposition`:
$(\mathbb{Q}^{\mathbb{Z}/2\mathbb{Z}}, \tau_{\mathrm{cyc}})$ decomposes into $m = 2$ pairwise
coprime minimal prime quotients via a Chinese Remainder ring isomorphism. -/
theorem Pi.exists_minimalPrime_decomposition_cyclicShiftEquiv_rat_two :
    ∃ (P : ZMod 2 → Ideal (ZMod 2 → ℚ))
      (e : (ZMod 2 → ℚ) ≃+* ∀ i : ZMod 2, (ZMod 2 → ℚ) ⧸ P i),
      (∀ i : ZMod 2, P i ∈ minimalPrimes (ZMod 2 → ℚ)) ∧
      Function.Injective P ∧
      Pairwise (Function.onFun IsCoprime P) ∧
      (∀ i : ZMod 2,
        P (i + 1) = (P i).comap (Pi.cyclicShiftEquiv ℚ 2 : (ZMod 2 → ℚ) →+* (ZMod 2 → ℚ))) ∧
      (⨅ i : ZMod 2, P i) = ⊥ ∧
      (∀ (f : ZMod 2 → ℚ) (i : ZMod 2), e f i = Ideal.Quotient.mk (P i) f) ∧
      (∀ i : ZMod 2, IsDomain ((ZMod 2 → ℚ) ⧸ P i)) := by
  have aux : ∀ (m : ℕ),
      (Pi.isSimpleDifferenceRing_cyclicShiftEquiv ℚ 2).minimalPrimePeriod = m →
      ∃ (P : ZMod m → Ideal (ZMod 2 → ℚ))
        (e : (ZMod 2 → ℚ) ≃+* ∀ i : ZMod m, (ZMod 2 → ℚ) ⧸ P i),
        (∀ i : ZMod m, P i ∈ minimalPrimes (ZMod 2 → ℚ)) ∧
        Function.Injective P ∧
        Pairwise (Function.onFun IsCoprime P) ∧
        (∀ i : ZMod m,
          P (i + 1) = (P i).comap (Pi.cyclicShiftEquiv ℚ 2 : (ZMod 2 → ℚ) →+* (ZMod 2 → ℚ))) ∧
        (⨅ i : ZMod m, P i) = ⊥ ∧
        (∀ (f : ZMod 2 → ℚ) (i : ZMod m), e f i = Ideal.Quotient.mk (P i) f) ∧
        (∀ i : ZMod m, IsDomain ((ZMod 2 → ℚ) ⧸ P i)) := by
    intro m hm
    subst hm
    let h := Pi.isSimpleDifferenceRing_cyclicShiftEquiv ℚ 2
    exact ⟨h.minimalPrimeOrbit, h.minimalPrimeQuotientEquiv, h.minimalPrimeOrbit_mem,
      h.injective_minimalPrimeOrbit, h.pairwise_isCoprime_minimalPrimeOrbit,
      h.minimalPrimeOrbit_add_one, h.iInf_minimalPrimeOrbit,
      h.minimalPrimeQuotientEquiv_apply, h.isDomain_quotient_minimalPrimeOrbit⟩
  exact aux 2 Pi.minimalPrimePeriod_cyclicShiftEquiv_rat_two

/-- Concrete example of `Ideal.IsDifference.isReflexiveDifference_of_isNoetherianRing` on a
proper nonzero ideal: in the Noetherian ring $(\mathbb{Z}/2\mathbb{Z})[X]$, the Artin--Schreier
difference ideal $(X^2 - X)$ is automatically reflexive under `Polynomial.shiftEquiv (ZMod 2)`. -/
theorem Ideal.isReflexiveDifference_span_artinSchreier_zmod_two :
    (Ideal.span {(Polynomial.X ^ 2 - Polynomial.X : Polynomial (ZMod 2))}).IsReflexiveDifference
      (Polynomial.shiftEquiv (ZMod 2) : Polynomial (ZMod 2) →+* Polynomial (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Polynomial.isDifference_span_artinSchreier (ZMod 2) 2
    ).isReflexiveDifference_of_isNoetherianRing

/-- Counterexample showing that `Ideal.IsDifference.isReflexiveDifference_of_isNoetherianRing`
requires an automorphism: over the commutative Noetherian ring $\mathbb{Q}[X]$ under the
non-automorphic endomorphism $X \mapsto X^2$ (`RingHom.polyRatSqEndo`), the principal ideal $(X^2)$
is a difference ideal yet is not reflexive. -/
theorem Ideal.noetherian_not_isReflexiveDifference_span_X_sq_polyRatSqEndo :
    IsNoetherianRing (Polynomial ℚ) ∧
      ¬ RingHom.polyRatSqEndo.IsInversive ∧
      (Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)}).IsDifference RingHom.polyRatSqEndo ∧
      ¬ (Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)}).IsReflexiveDifference
        RingHom.polyRatSqEndo :=
  ⟨inferInstance, RingHom.not_isInversive_polyRatSqEndo,
    Ideal.isDifference_span_X_sq_polyRatSqEndo,
    Ideal.not_isReflexiveDifference_span_X_sq_polyRatSqEndo⟩

end ConcreteWitnesses
