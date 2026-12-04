/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Trunc

import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Length

/-!
# Finite Determinacy, Jet Truncation Stability, and Tangent-Cone Initial Forms

This module develops the commutative-algebraic finite determinacy, jet truncation invariance, and
homogeneous initial-form (tangent cone) theory for formal power series singularities.

## Main declarations
- `RingTheory.maximalIdeal_pow_smul_top_eq_bot_of_length_le`,
  `RingTheory.maximalIdeal_pow_le_of_length_quotient_le`,
  `RingTheory.maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le`,
  `MvPowerSeries.maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le`:
  explicit Nakayama exponent bound $\mathfrak{m}^\mu \subseteq J(f)$ when the Milnor algebra has
  length at most $\mu$.
- `MvPowerSeries.maximalIdeal_eq_span_X`, `MvPowerSeries.mem_maximalIdeal_pow_iff_le_order`:
  explicit variable-span description of $\mathfrak{m}$ and order characterization
  $g \in \mathfrak{m}^m \iff m \le \mathrm{ord}(g)$ for finitely many variables over a field.
- `MvPowerSeries.jacobianIdeal_add_of_order_ge`, `MvPowerSeries.milnorAlgebraAddEquiv`,
  `MvPowerSeries.milnorNumber_add_of_order_ge`, `MvPowerSeries.hasFiniteMilnorNumber_add_iff`,
  `MvPowerSeries.ne_zero_of_maximalIdeal_pow_le_jacobianIdeal`,
  `MvPowerSeries.order_le_of_maximalIdeal_pow_le_jacobianIdeal`,
  `MvPowerSeries.order_add_of_maximalIdeal_pow_le_jacobianIdeal`:
  higher-order perturbation stability for $g \in \mathfrak{m}^{\mu + 2}$ under
  $\mathfrak{m}^\mu \subseteq J(f)$.
- `MvPowerSeries.jetTrunc`, `MvPowerSeries.le_order_sub_jetTrunc`,
  `MvPowerSeries.jacobianIdeal_jetTrunc`, `MvPowerSeries.milnorAlgebraJetTruncEquiv`,
  `MvPowerSeries.milnorNumber_jetTrunc`, `MvPowerSeries.order_jetTrunc`:
  inclusive total-degree jet truncation $j^d f \in k[X_i]$ and exact invariance of the Jacobian
  ideal, Milnor algebra, Milnor number, and multiplicity at degree $d = \mu + 1$.
- `MvPowerSeries.homogeneousPart`, `MvPowerSeries.isHomogeneous_homogeneousPart`,
  `MvPowerSeries.homogeneousPart_ne_zero_of_order_eq`,
  `MvPowerSeries.homogeneousPart_eq_zero_of_lt_order`,
  `MvPowerSeries.le_order_sub_homogeneousPart`:
  polynomial degree-$m$ homogeneous part and tangent-cone initial form properties.
- `MvPowerSeries.exists_cusp_perturbation_stability_witness`,
  `MvPowerSeries.exists_cusp_perturbation_sharpness_witness`:
  concrete `[Nontrivial]` Brieskorn--Pham cusp witnesses over $\mathbb{Q}$.
-/

public section

section SharedPrivateHelpers

private noncomputable def milnorEquivOfJacobianEq {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {D : σ → Derivation k A A} {f g : A}
    (h : RingTheory.jacobianIdeal D f = RingTheory.jacobianIdeal D g) :
    RingTheory.MilnorAlgebra D f ≃ₐ[k] RingTheory.MilnorAlgebra D g :=
  AlgEquiv.ofAlgHom
    (RingTheory.liftMilnor D f (RingTheory.mkMilnor D g) fun i ↦
      RingTheory.mkMilnor_eq_zero_iff.mpr (h ▸ RingTheory.derivation_mem_jacobianIdeal D f i))
    (RingTheory.liftMilnor D g (RingTheory.mkMilnor D f) fun i ↦
      RingTheory.mkMilnor_eq_zero_iff.mpr
        (h.symm ▸ RingTheory.derivation_mem_jacobianIdeal D g i))
    (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun _ ↦ by simp))
    (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun _ ↦ by simp))

private lemma milnorEquivOfJacobianEq_mkMilnor {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {D : σ → Derivation k A A} {f g : A}
    (h : RingTheory.jacobianIdeal D f = RingTheory.jacobianIdeal D g) (a : A) :
    milnorEquivOfJacobianEq h (RingTheory.mkMilnor D f a) = RingTheory.mkMilnor D g a := by
  simp [milnorEquivOfJacobianEq]

private lemma milnorEquivOfJacobianEq_symm_mkMilnor {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {D : σ → Derivation k A A} {f g : A}
    (h : RingTheory.jacobianIdeal D f = RingTheory.jacobianIdeal D g) (a : A) :
    (milnorEquivOfJacobianEq h).symm (RingTheory.mkMilnor D g a) = RingTheory.mkMilnor D f a := by
  simp [milnorEquivOfJacobianEq]

end SharedPrivateHelpers

namespace RingTheory

section LocalNakayamaBound

/-- **Explicit Nakayama exponent bound on module length**: if an $A$-module $M$ over a commutative
local ring $(A, \mathfrak{m})$ satisfies $\mathrm{length}_A(M) \le n$ for $n \in \mathbb{N}$, then
$\mathfrak{m}^n \cdot \top = \bot$ in $M$. -/
theorem maximalIdeal_pow_smul_top_eq_bot_of_length_le {A M : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] {n : ℕ} (hlen : Module.length A M ≤ n) :
    (IsLocalRing.maximalIdeal A ^ n) • (⊤ : Submodule A M) = ⊥ := by
  have hfin : IsFiniteLength A M :=
    Module.length_ne_top_iff.mp (lt_of_le_of_lt hlen (ENat.natCast_lt_top n)).ne
  have hNoeth : IsNoetherian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  let F : ℕ → Submodule A M := fun j ↦ (IsLocalRing.maximalIdeal A ^ j) • (⊤ : Submodule A M)
  have hanti : Antitone F := fun i j hij ↦
    Submodule.smul_mono_left (Ideal.pow_le_pow_right hij)
  by_contra hFn
  have hstep : ∃ j : Fin n, F (j + 1) = F j := by
    by_contra! hne
    have hlt : ∀ j : Fin n, F (j + 1) < F j := fun j ↦
      lt_of_le_of_ne (hanti (Nat.le_succ j)) (hne j)
    let G : Fin (n + 2) → Submodule A M :=
      Fin.cons ⊥ (fun i : Fin (n + 1) ↦ F (n - i))
    have hstrict : StrictMono G :=
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · change ⊥ < F n
          exact bot_lt_iff_ne_bot.mpr hFn
        · change F (n - (i.castSucc : ℕ)) < F (n - (i.succ : ℕ))
          rw [Fin.val_castSucc, Fin.val_succ]
          have hi : (i : ℕ) < n := i.2
          have h1 : n - (i : ℕ) = (n - 1 - (i : ℕ)) + 1 := by omega
          have h2 : n - ((i : ℕ) + 1) = n - 1 - (i : ℕ) := by omega
          rw [h1, h2]
          exact hlt ⟨n - 1 - (i : ℕ), by omega⟩
    have hs_le : ((n + 1 : ℕ) : ℕ∞) ≤ Module.length A M := by
      rw [Module.length_eq_height]
      exact Order.length_le_height (p := .mk (n + 1) G hstrict) le_top
    exact not_lt_of_ge hlen (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hs_le)
  obtain ⟨j, hj⟩ := hstep
  have hsmul : F j ≤ IsLocalRing.maximalIdeal A • F j := by
    have heq : F j = IsLocalRing.maximalIdeal A • F j := by
      calc F j = F (j + 1) := hj.symm
        _ = (IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A ^ (j : ℕ)) • ⊤ := by
          dsimp [F]; rw [pow_succ']
        _ = IsLocalRing.maximalIdeal A • F j := mul_smul _ _ _
    exact heq.le
  have hbot : F j = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A) (F j)
      (hNoeth.noetherian _) hsmul
      (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal A))
  exact hFn (le_bot_iff.mp ((hanti (Nat.le_of_lt j.2)).trans hbot.le))

/-- **Explicit Nakayama exponent bound for quotient ideals**: if $(A, \mathfrak{m})$ is a
commutative local ring and $I \subseteq A$ is an ideal with $\mathrm{length}_A(A / I) \le n$
($n \in \mathbb{N}$), then $\mathfrak{m}^n \subseteq I$. -/
theorem maximalIdeal_pow_le_of_length_quotient_le {A : Type*} [CommRing A] [IsLocalRing A]
    {I : Ideal A} {n : ℕ} (hlen : Module.length A (A ⧸ I) ≤ n) :
    IsLocalRing.maximalIdeal A ^ n ≤ I := by
  have hbot := maximalIdeal_pow_smul_top_eq_bot_of_length_le hlen
  intro a ha
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmem : a • (1 : A ⧸ I) ∈ (IsLocalRing.maximalIdeal A ^ n) • (⊤ : Submodule A (A ⧸ I)) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at hmem
  simpa [Algebra.smul_def] using hmem

/-- **Explicit Nakayama exponent bound for Milnor algebras**: if $(A, \mathfrak{m})$ is a
commutative local $k$-algebra over a field $k$ such that $k \to A / \mathfrak{m}$ is surjective,
and $f \in A$ satisfies $\mu_D(f) \le n$ ($n \in \mathbb{N}$), then
$\mathfrak{m}^n \subseteq J_D(f)$. -/
theorem maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le {k A σ : Type*} [Field k]
    [CommRing A] [IsLocalRing A] [Algebra k A]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField A)))
    {D : σ → Derivation k A A} {f : A} {n : ℕ} (hμ : milnorNumber D f ≤ n) :
    IsLocalRing.maximalIdeal A ^ n ≤ jacobianIdeal D f := by
  have : IsLocalHom (algebraMap k A) := ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, map_zero] at ha; exact not_isUnit_zero ha⟩
  have hmk_zero : ∀ i, Ideal.Quotient.mkₐ k (jacobianIdeal D f) (D i f) = 0 := fun i ↦ by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact derivation_mem_jacobianIdeal D f i
  let eqvK : MilnorAlgebra D f ≃ₐ[k] A ⧸ jacobianIdeal D f :=
    AlgEquiv.ofAlgHom
      (liftMilnor D f (Ideal.Quotient.mkₐ k (jacobianIdeal D f)) hmk_zero)
      (Ideal.Quotient.liftₐ (jacobianIdeal D f) (mkMilnor D f) fun _ ha ↦
        mkMilnor_eq_zero_iff.mpr ha)
      (AlgHom.ext fun x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change liftMilnor D f (Ideal.Quotient.mkₐ k (jacobianIdeal D f)) hmk_zero
          (mkMilnor D f a) = Ideal.Quotient.mk (jacobianIdeal D f) a
        rw [liftMilnor_mkMilnor, Ideal.Quotient.mkₐ_eq_mk])
      (milnorAlgebra_algHom_ext (AlgHom.ext fun a ↦ by simp; rfl))
  have hlenK : Module.length k (A ⧸ jacobianIdeal D f) = milnorNumber D f := by
    rw [milnorNumber_def]
    exact eqvK.symm.toLinearEquiv.length_eq
  have hres_len : Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField A) = 1 := by
    rw [(Module.length_eq_of_surjective (IsLocalRing.residue_surjective (R := k))).symm,
      Module.length_eq_of_surjective hres,
      ← Module.length_eq_of_surjective (IsLocalRing.residue_surjective (R := A)),
      TauCeti.length_residueField_eq_one]
  exact maximalIdeal_pow_le_of_length_quotient_le (by
    have hrest := IsLocalRing.length_restrictScalars k A (A ⧸ jacobianIdeal D f)
    rw [hres_len, mul_one, hlenK] at hrest
    exact hrest ▸ hμ)

end LocalNakayamaBound

end RingTheory

namespace MvPowerSeries

section MaximalIdealAndOrder

private lemma exists_X_mul_sum_of_one_le_order {σ k : Type*} [CommSemiring k] [Fintype σ]
    {g : MvPowerSeries σ k} (hord : (1 : ℕ∞) ≤ g.order) :
    ∃ q : σ → MvPowerSeries σ k,
      g = ∑ i : σ, X i * q i ∧
      ∀ i d, coeff d (q i) ≠ 0 → coeff (d + Finsupp.single i 1) g ≠ 0 := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let q : σ → MvPowerSeries σ k := fun i d ↦
    if ∀ j, e j < e i → d j = 0 then coeff (d + Finsupp.single i 1) g else 0
  refine ⟨q, ?_, fun i d hnz ↦ ?_⟩
  · ext d
    rw [map_sum]
    by_cases hd0 : d = 0
    · subst hd0
      have hg0 : coeff 0 g = 0 := coeff_of_lt_order (lt_of_lt_of_le (by simp) hord)
      rw [hg0, eq_comm]
      exact Finset.sum_eq_zero fun i _ ↦ coeff_zero_X_mul (q i) i
    · have hne : ∃ i, d i ≠ 0 := by
        by_contra! hall
        exact hd0 (Finsupp.ext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      let S : Finset (Fin (Fintype.card σ)) :=
        Finset.univ.filter fun t ↦ d (e.symm t) ≠ 0
      have hS : S.Nonempty :=
        ⟨e i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi₀⟩⟩
      let i_min : σ := e.symm (S.min' hS)
      have hi_min_ne : d i_min ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
      have he_imin : e i_min = S.min' hS := Equiv.apply_symm_apply e _
      have hi_min_lt : ∀ j, e j < e i_min → d j = 0 := fun j hj ↦ by
        by_contra hnz
        exact not_le_of_gt (he_imin ▸ hj)
          (S.min'_le (e j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hnz⟩))
      have hle_single : Finsupp.single i_min 1 ≤ d := fun j ↦ by
        by_cases hj : j = i_min
        · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr hi_min_ne
        · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
      rw [Finset.sum_eq_single i_min]
      · rw [X_def, coeff_monomial_mul, ite_eq_left hle_single, one_mul]
        let d' : σ →₀ ℕ := d - Finsupp.single i_min 1
        change coeff d g = if ∀ j, e j < e i_min → d' j = 0
          then coeff (d' + Finsupp.single i_min 1) g else 0
        have hd'_add : d' + Finsupp.single i_min 1 = d := tsub_add_cancel_of_le hle_single
        have hd'_zero : ∀ j, e j < e i_min → d' j = 0 := fun j hj ↦ by
          simp [d', hi_min_lt j hj]
        rw [hd'_add, ite_eq_left hd'_zero]
      · intro i _ hne_i
        rw [X_def, coeff_monomial_mul]
        split_ifs with hle_i
        · rw [one_mul]
          let d' : σ →₀ ℕ := d - Finsupp.single i 1
          change (if ∀ j, e j < e i → d' j = 0 then coeff (d' + Finsupp.single i 1) g else 0) = 0
          rw [ite_eq_right_iff]
          intro hall_j
          exfalso
          rcases lt_trichotomy (e i) (e i_min) with h1 | h2 | h3
          · have hdi : 1 ≤ d i := by simpa using hle_i i
            exact absurd (hi_min_lt i h1) (by omega)
          · exact hne_i (e.injective h2)
          · have hd_imin : d' i_min = d i_min := by
              simp [d', Finsupp.single_eq_of_ne hne_i.symm]
            exact hi_min_ne (hd_imin ▸ hall_j i_min h3)
        · rfl
      · exact fun hi ↦ absurd (Finset.mem_univ i_min) hi
  · change (if ∀ j, e j < e i → d j = 0 then coeff (d + Finsupp.single i 1) g else 0) ≠ 0 at hnz
    split_ifs at hnz with hcond
    · exact hnz
    · exact absurd rfl hnz

/-- Over a field $k$ and a finite index set $\sigma$, the maximal ideal of
$k\llbracket X_i : i \in \sigma \rrbracket$ is generated by the coordinate variables $X_i$. -/
theorem maximalIdeal_eq_span_X {σ k : Type*} [Field k] [Finite σ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ k) =
      Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) := by
  cases nonempty_fintype σ
  refine le_antisymm (fun g hg ↦ ?_) (Ideal.span_le.mpr ?_)
  · have hord : (1 : ℕ∞) ≤ g.order := by
      rw [one_le_order_iff_constCoeff_eq_zero, ← RingHom.mem_ker,
        ← maximalIdeal_eq_ker_constantCoeff]
      exact hg
    obtain ⟨q, rfl, _⟩ := exists_X_mul_sum_of_one_le_order hord
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right (q i) _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker]
    exact constantCoeff_X i

/-- Over a field $k$, the canonical map $k \to \kappa(k\llbracket X_i \rrbracket)$ onto the residue
field of $k\llbracket X_i \rrbracket$ is surjective. -/
theorem surjective_algebraMap_residueField {σ k : Type*} [Field k] :
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField (MvPowerSeries σ k))) := by
  intro x
  obtain ⟨g, rfl⟩ := IsLocalRing.residue_surjective x
  refine ⟨g.constantCoeff, ?_⟩
  rw [IsScalarTower.algebraMap_apply k (MvPowerSeries σ k)
    (IsLocalRing.ResidueField (MvPowerSeries σ k)), algebraMap_apply]
  change IsLocalRing.residue (MvPowerSeries σ k) (C g.constantCoeff) =
    IsLocalRing.residue (MvPowerSeries σ k) g
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]

/-- **Explicit Nakayama exponent bound for formal power series**: if
$f \in k\llbracket X_i \rrbracket$ satisfies $\mu(f) \le \mu$ for $\mu \in \mathbb{N}$, then
$\mathfrak{m}^\mu \subseteq J(f)$. -/
theorem maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le {σ k : Type*} [Field k]
    {f : MvPowerSeries σ k} {μ : ℕ} (hμ : f.milnorNumber ≤ μ) :
    IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f :=
  RingTheory.maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le
    surjective_algebraMap_residueField hμ

/-- Over a field $k$ and a finite index set $\sigma$, a formal power series
$g \in k\llbracket X_i \rrbracket$ belongs to $\mathfrak{m}^m$ if and only if
$m \le \mathrm{ord}(g)$. -/
@[simp, grind =] theorem mem_maximalIdeal_pow_iff_le_order {σ k : Type*} [Field k] [Finite σ]
    {m : ℕ} {g : MvPowerSeries σ k} :
    g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ m ↔ (m : ℕ∞) ≤ g.order := by
  refine ⟨fun hg ↦ ?_, fun hord ↦ ?_⟩
  · induction hg using Submodule.pow_induction_on_left' with
    | algebraMap _ => simp
    | add _ _ _ _ _ ihx ihy => exact le_trans (le_inf ihx ihy) min_order_le_add
    | mem_mul x hx r y _ ihy =>
      rw [maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker,
        ← one_le_order_iff_constCoeff_eq_zero] at hx
      calc ((r + 1 : ℕ) : ℕ∞) = 1 + (r : ℕ∞) := by push_cast; rw [add_comm]
        _ ≤ x.order + y.order := add_le_add hx ihy
        _ ≤ (x * y).order := le_order_mul
  · cases nonempty_fintype σ
    induction m generalizing g with
    | zero => simp
    | succ m ih =>
      have h1 : (1 : ℕ∞) ≤ g.order := le_trans (by norm_num) hord
      obtain ⟨q, rfl, hq_nz⟩ := exists_X_mul_sum_of_one_le_order h1
      have hq_ord : ∀ i : σ, (m : ℕ∞) ≤ (q i).order := fun i ↦ by
        refine nat_le_order fun d hd ↦ ?_
        by_contra hnz
        have hgnz := hq_nz i d hnz
        refine hgnz (coeff_of_lt_order (lt_of_lt_of_le ?_ hord))
        have hdeg : (d + Finsupp.single i 1).degree = d.degree + 1 := by simp
        rw [hdeg]
        exact Nat.cast_lt.mpr (Nat.add_lt_add_right hd 1)
      rw [pow_succ']
      refine Ideal.sum_mem _ fun i _ ↦ Submodule.mul_mem_mul ?_ (ih (hq_ord i))
      rw [maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker]
      exact constantCoeff_X i

end MaximalIdealAndOrder

/-! ### Higher-Order Perturbation Stability and Inclusive Jet Truncation -/

section PerturbationAndJet

/-- Adding any formal power series increases the order of a partial derivative by at least
$\mathrm{ord}(g) - 1$: if $(m + 1 : \mathbb{N}\infty) \le \mathrm{ord}(g)$, then
$(m : \mathbb{N}\infty) \le \mathrm{ord}(\partial_{X_i} g)$. -/
theorem le_order_pderiv_of_succ_le_order {σ R : Type*} [CommSemiring R]
    {g : MvPowerSeries σ R} {m : ℕ} (hg : ((m + 1 : ℕ) : ℕ∞) ≤ g.order) (i : σ) :
    (m : ℕ∞) ≤ (pderiv i g).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [coeff_pderiv]
  have h0 : coeff (d + Finsupp.single i 1) g = 0 := by
    refine coeff_of_lt_order (lt_of_lt_of_le ?_ hg)
    have hdeg : (d + Finsupp.single i 1).degree = d.degree + 1 := by simp
    rw [hdeg]
    exact Nat.cast_lt.mpr (Nat.add_lt_add_right hd 1)
  rw [h0, zero_mul]

/-- **Jacobian ideal perturbation invariance**: if $\sigma$ is finite, $k$ is a field,
$\mathfrak{m}^\mu \subseteq J(f)$ in $k\llbracket X_i \rrbracket$, and
$\mathrm{ord}(g) \ge \mu + 2$, then $J(f + g) = J(f)$. -/
theorem jacobianIdeal_add_of_order_ge {σ k : Type*} [Field k] [Finite σ]
    {f g : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) :
    jacobianIdeal (f + g) = jacobianIdeal f := by
  have hpg : ∀ i : σ, pderiv i g ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ k) • jacobianIdeal f := fun i ↦ by
    have hord : ((μ + 1 : ℕ) : ℕ∞) ≤ (pderiv i g).order :=
      le_order_pderiv_of_succ_le_order (m := μ + 1) hg i
    have hmem : pderiv i g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ (μ + 1) :=
      mem_maximalIdeal_pow_iff_le_order.mpr hord
    rw [pow_succ'] at hmem
    rw [smul_eq_mul]
    exact Ideal.mul_mono_right hJ hmem
  have hfg_le : jacobianIdeal (f + g) ≤ jacobianIdeal f := by
    rw [RingTheory.jacobianIdeal_le_iff]
    intro i
    rw [map_add]
    refine Ideal.add_mem _ (RingTheory.derivation_mem_jacobianIdeal _ f i) ?_
    exact Submodule.smul_le_right (hpg i)
  have hf_le : jacobianIdeal f ≤
      jacobianIdeal (f + g) ⊔
        IsLocalRing.maximalIdeal (MvPowerSeries σ k) • jacobianIdeal f := by
    rw [RingTheory.jacobianIdeal_le_iff]
    intro i
    have heq : pderiv i f = pderiv i (f + g) - pderiv i g := by rw [map_add, add_sub_cancel_right]
    rw [heq]
    exact sub_mem (Ideal.mem_sup_left (RingTheory.derivation_mem_jacobianIdeal _ (f + g) i))
      (Ideal.mem_sup_right (hpg i))
  have hfg : (jacobianIdeal f).FG := by
    change (RingTheory.jacobianIdeal (MvPowerSeries.pderiv (R := k)) f).FG
    rw [RingTheory.jacobianIdeal_def]
    exact Submodule.fg_span (Set.finite_range _)
  have hf_le' : jacobianIdeal f ≤ jacobianIdeal (f + g) :=
    Submodule.le_of_le_smul_of_le_jacobson hfg
      (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal _))
      hf_le
  exact le_antisymm hfg_le hf_le'

/-- Canonical $k$-algebra isomorphism $M(f + g) \simeq_k M(f)$ under
$\mathfrak{m}^\mu \subseteq J(f)$ and $\mathrm{ord}(g) \ge \mu + 2$. -/
noncomputable def milnorAlgebraAddEquiv {σ k : Type*} [Field k] [Finite σ]
    {f g : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) :
    MilnorAlgebra (f + g) ≃ₐ[k] MilnorAlgebra f :=
  milnorEquivOfJacobianEq (jacobianIdeal_add_of_order_ge hJ hg)

/-- Action of `milnorAlgebraAddEquiv` on Milnor quotient classes. -/
@[simp, grind =] theorem milnorAlgebraAddEquiv_mkMilnor {σ k : Type*} [Field k] [Finite σ]
    {f g : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) (a : MvPowerSeries σ k) :
    milnorAlgebraAddEquiv hJ hg (mkMilnor (f + g) a) = mkMilnor f a :=
  milnorEquivOfJacobianEq_mkMilnor (jacobianIdeal_add_of_order_ge hJ hg) a

/-- Inverse action of `milnorAlgebraAddEquiv` on Milnor quotient classes. -/
@[simp, grind =] theorem milnorAlgebraAddEquiv_symm_mkMilnor {σ k : Type*} [Field k] [Finite σ]
    {f g : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) (a : MvPowerSeries σ k) :
    (milnorAlgebraAddEquiv hJ hg).symm (mkMilnor f a) = mkMilnor (f + g) a :=
  milnorEquivOfJacobianEq_symm_mkMilnor (jacobianIdeal_add_of_order_ge hJ hg) a

/-- **Milnor number perturbation invariance**: if $\mathfrak{m}^\mu \subseteq J(f)$ and
$\mathrm{ord}(g) \ge \mu + 2$, then $\mu(f + g) = \mu(f)$. -/
theorem milnorNumber_add_of_order_ge {σ k : Type*} [Field k] [Finite σ]
    {f g : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) :
    milnorNumber (f + g) = milnorNumber f := by
  rw [milnorNumber_def, milnorNumber_def]
  exact (milnorAlgebraAddEquiv hJ hg).toLinearEquiv.length_eq

/-- Equivalence of `HasFiniteMilnorNumber` under perturbations of order at least $\mu + 2$ when
$\mathfrak{m}^\mu \subseteq J(f)$. -/
theorem hasFiniteMilnorNumber_add_iff {σ k : Type*} [Field k] [Finite σ]
    {f g : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) :
    HasFiniteMilnorNumber (f + g) ↔ HasFiniteMilnorNumber f := by
  rw [hasFiniteMilnorNumber_def, hasFiniteMilnorNumber_def, milnorNumber_add_of_order_ge hJ hg]

/-- **Multiplicity bound from Jacobian containment**: in at least one variable over a field $k$,
if $\mathfrak{m}^\mu \subseteq J(f)$ for $\mu \in \mathbb{N}$, then $\mathrm{ord}(f) \le \mu + 1$.
-/
theorem order_le_of_maximalIdeal_pow_le_jacobianIdeal {σ k : Type*} [Field k] [Finite σ]
    [Nonempty σ] {f : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f) :
    f.order ≤ ((μ + 1 : ℕ) : ℕ∞) := by
  by_contra! hgt
  have hge : ((μ + 2 : ℕ) : ℕ∞) ≤ f.order := Order.add_one_le_of_lt hgt
  have hJ_le : jacobianIdeal f ≤ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ (μ + 1) := by
    rw [RingTheory.jacobianIdeal_le_iff]
    intro i
    exact mem_maximalIdeal_pow_iff_le_order.mpr (le_order_pderiv_of_succ_le_order hge i)
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hx_mem : (X i₀ : MvPowerSeries σ k) ^ μ ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ := by
    refine Ideal.pow_mem_pow ?_ μ
    rw [maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker]
    exact constantCoeff_X i₀
  have hx_ord : ((μ + 1 : ℕ) : ℕ∞) ≤ ((X i₀ : MvPowerSeries σ k) ^ μ).order :=
    mem_maximalIdeal_pow_iff_le_order.mp (hJ_le (hJ hx_mem))
  have hlt_ord : ((Finsupp.single i₀ μ).degree : ℕ∞) < ((X i₀ : MvPowerSeries σ k) ^ μ).order := by
    refine lt_of_lt_of_le ?_ hx_ord
    simp only [Finsupp.degree_single]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self μ)
  have hcoeff : coeff (Finsupp.single i₀ μ) ((X i₀ : MvPowerSeries σ k) ^ μ) = 0 :=
    coeff_of_lt_order hlt_ord
  classical
  rw [coeff_X_pow, ite_eq_left rfl] at hcoeff
  exact one_ne_zero hcoeff

/-- In at least one variable over a field $k$, any formal power series satisfying
$\mathfrak{m}^\mu \subseteq J(f)$ is nonzero. -/
theorem ne_zero_of_maximalIdeal_pow_le_jacobianIdeal {σ k : Type*} [Field k] [Finite σ]
    [Nonempty σ] {f : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f) :
    f ≠ 0 := by
  intro hf0
  have hle := order_le_of_maximalIdeal_pow_le_jacobianIdeal hJ
  rw [hf0, order_zero] at hle
  exact (ENat.natCast_lt_top (μ + 1)).not_ge hle

/-- **Multiplicity perturbation invariance**: in at least one variable over a field $k$, if
$\mathfrak{m}^\mu \subseteq J(f)$ and $\mathrm{ord}(g) \ge \mu + 2$, then
$\mathrm{ord}(f + g) = \mathrm{ord}(f)$. -/
theorem order_add_of_maximalIdeal_pow_le_jacobianIdeal {σ k : Type*} [Field k] [Finite σ]
    [Nonempty σ] {f g : MvPowerSeries σ k} {μ : ℕ}
    (hJ : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ μ ≤ jacobianIdeal f)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) :
    (f + g).order = f.order := by
  have hlt : f.order < g.order := lt_of_le_of_lt
    (order_le_of_maximalIdeal_pow_le_jacobianIdeal hJ)
    (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self (μ + 1))) hg)
  rw [order_add_of_order_ne hlt.ne, inf_eq_left.mpr hlt.le]

/-- **Inclusive total-degree $d$-jet truncation** $j^d f \in R[X_i]$ of a multivariate formal power
series $f \in R\llbracket X_i \rrbracket$ in finitely many variables, keeping all monomials of
total degree $\le d$. -/
noncomputable def jetTrunc {σ R : Type*} [Finite σ] [CommSemiring R] (d : ℕ)
    (f : MvPowerSeries σ R) : MvPolynomial σ R :=
  truncTotal (d + 1) f

/-- Definitional unfolding of `MvPowerSeries.jetTrunc` via `MvPowerSeries.truncTotal (d + 1)`. -/
theorem jetTrunc_def {σ R : Type*} [Finite σ] [CommSemiring R] (d : ℕ)
    (f : MvPowerSeries σ R) :
    jetTrunc d f = truncTotal (d + 1) f := by rfl

/-- Coefficient formula for `MvPowerSeries.jetTrunc`. -/
@[simp, grind =] theorem coeff_jetTrunc {σ R : Type*} [Finite σ] [CommSemiring R] (d : ℕ)
    (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    (jetTrunc d f).coeff e = if e.degree ≤ d then f.coeff e else 0 := by
  rw [jetTrunc_def, coeff_truncTotal_eq_ite]
  congr 1
  exact propext Nat.lt_succ_iff

/-- Total degree of `jetTrunc d f` is at most $d$. -/
theorem totalDegree_jetTrunc_le {σ R : Type*} [Finite σ] [CommSemiring R] (d : ℕ)
    (f : MvPowerSeries σ R) :
    (jetTrunc d f).totalDegree ≤ d := by
  rw [jetTrunc_def]
  exact Nat.lt_succ_iff.mp (totalDegree_truncTotal_lt f (Nat.succ_ne_zero d))

/-- The tail $f - j^d f$ after inclusive $d$-jet truncation has order at least $d + 1$. -/
theorem le_order_sub_jetTrunc {σ R : Type*} [Finite σ] [CommRing R] (d : ℕ)
    (f : MvPowerSeries σ R) :
    ((d + 1 : ℕ) : ℕ∞) ≤ (f - (jetTrunc d f : MvPowerSeries σ R)).order := by
  refine nat_le_order fun e he ↦ ?_
  rw [map_sub, MvPolynomial.coeff_coe, coeff_jetTrunc,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.lt_succ_iff.mp he) hnot), sub_self]

/-- **Jet truncation Jacobian invariance**: if $f \in k\llbracket X_i \rrbracket$ satisfies
$\mu(f) \le \mu$ for $\mu \in \mathbb{N}$, then its $(\mu + 1)$-jet polynomial $j^{\mu + 1} f$
has the exact same formal Jacobian ideal as $f$. -/
theorem jacobianIdeal_jetTrunc {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} {μ : ℕ} (hμ : f.milnorNumber ≤ μ) :
    jacobianIdeal (jetTrunc (μ + 1) f : MvPowerSeries σ k) = jacobianIdeal f := by
  have hJ := maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le hμ
  have hord : ((μ + 2 : ℕ) : ℕ∞) ≤
      ((jetTrunc (μ + 1) f : MvPowerSeries σ k) - f).order := by
    rw [← neg_sub, order_neg]
    exact le_order_sub_jetTrunc (μ + 1) f
  have hadd : f + ((jetTrunc (μ + 1) f : MvPowerSeries σ k) - f) =
      (jetTrunc (μ + 1) f : MvPowerSeries σ k) := add_sub_cancel _ _
  simpa only [hadd] using jacobianIdeal_add_of_order_ge hJ hord

/-- Canonical $k$-algebra isomorphism $M(j^{\mu + 1} f) \simeq_k M(f)$ when $\mu(f) \le \mu$. -/
noncomputable def milnorAlgebraJetTruncEquiv {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} {μ : ℕ} (hμ : f.milnorNumber ≤ μ) :
    MilnorAlgebra (jetTrunc (μ + 1) f : MvPowerSeries σ k) ≃ₐ[k] MilnorAlgebra f :=
  milnorEquivOfJacobianEq (jacobianIdeal_jetTrunc hμ)

/-- Action of `milnorAlgebraJetTruncEquiv` on Milnor quotient classes. -/
@[simp, grind =] theorem milnorAlgebraJetTruncEquiv_mkMilnor {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} {μ : ℕ} (hμ : f.milnorNumber ≤ μ) (a : MvPowerSeries σ k) :
    milnorAlgebraJetTruncEquiv hμ (mkMilnor (jetTrunc (μ + 1) f : MvPowerSeries σ k) a) =
      mkMilnor f a :=
  milnorEquivOfJacobianEq_mkMilnor (jacobianIdeal_jetTrunc hμ) a

/-- **Jet truncation Milnor number invariance**: if $f \in k\llbracket X_i \rrbracket$ satisfies
$\mu(f) \le \mu$, then $\mu(j^{\mu + 1} f) = \mu(f)$. -/
theorem milnorNumber_jetTrunc {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} {μ : ℕ} (hμ : f.milnorNumber ≤ μ) :
    milnorNumber (jetTrunc (μ + 1) f : MvPowerSeries σ k) = milnorNumber f := by
  rw [milnorNumber_def, milnorNumber_def]
  exact (milnorAlgebraJetTruncEquiv hμ).toLinearEquiv.length_eq

/-- **Jet truncation multiplicity invariance**: in at least one variable over a field $k$, if
$f \in k\llbracket X_i \rrbracket$ satisfies $\mu(f) \le \mu$, then
$\mathrm{ord}(j^{\mu + 1} f) = \mathrm{ord}(f)$. -/
theorem order_jetTrunc {σ k : Type*} [Field k] [Finite σ] [Nonempty σ]
    {f : MvPowerSeries σ k} {μ : ℕ} (hμ : f.milnorNumber ≤ μ) :
    ((jetTrunc (μ + 1) f : MvPowerSeries σ k)).order = f.order := by
  have hJ := maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le hμ
  have hord : ((μ + 2 : ℕ) : ℕ∞) ≤
      ((jetTrunc (μ + 1) f : MvPowerSeries σ k) - f).order := by
    rw [← neg_sub, order_neg]
    exact le_order_sub_jetTrunc (μ + 1) f
  have hadd : f + ((jetTrunc (μ + 1) f : MvPowerSeries σ k) - f) =
      (jetTrunc (μ + 1) f : MvPowerSeries σ k) := add_sub_cancel _ _
  simpa only [hadd] using order_add_of_maximalIdeal_pow_le_jacobianIdeal hJ hord

end PerturbationAndJet

/-! ### Homogeneous Parts and Tangent-Cone Initial Forms -/

section HomogeneousPart

/-- **Polynomial homogeneous part** of degree $m$ of a formal power series
$f \in R\llbracket X_i \rrbracket$ in finitely many variables, collecting all monomials of total
degree exactly $m$ as a multivariate polynomial in $R[X_i]$. When $m = \mathrm{ord}(f)$, this is
the initial form $\mathrm{in}(f)$ defining the algebraic tangent cone. -/
noncomputable def homogeneousPart {σ R : Type*} [Finite σ] [CommSemiring R] (m : ℕ)
    (f : MvPowerSeries σ R) : MvPolynomial σ R :=
  truncFinset R ((Finsupp.finite_of_degree_le m).toFinset.filter fun e ↦ e.degree = m) f

/-- Definitional unfolding of `MvPowerSeries.homogeneousPart`. -/
theorem homogeneousPart_def {σ R : Type*} [Finite σ] [CommSemiring R] (m : ℕ)
    (f : MvPowerSeries σ R) :
    homogeneousPart m f =
      truncFinset R ((Finsupp.finite_of_degree_le m).toFinset.filter fun e ↦ e.degree = m) f := by
  rfl

/-- Coefficient formula for `MvPowerSeries.homogeneousPart`. -/
@[simp, grind =] theorem coeff_homogeneousPart {σ R : Type*} [Finite σ] [CommSemiring R] (m : ℕ)
    (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    (homogeneousPart m f).coeff e = if e.degree = m then f.coeff e else 0 := by
  classical
  rw [homogeneousPart_def, coeff_truncFinset]
  congr 1
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact propext ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- Coercing `homogeneousPart m f` back to `MvPowerSeries σ R` recovers
`MvPowerSeries.homogeneousComponent m f`. -/
@[simp] theorem coe_homogeneousPart {σ R : Type*} [Finite σ] [CommSemiring R] (m : ℕ)
    (f : MvPowerSeries σ R) :
    ((homogeneousPart m f : MvPolynomial σ R) : MvPowerSeries σ R) =
      homogeneousComponent m f := by
  ext e
  rw [MvPolynomial.coeff_coe, coeff_homogeneousPart, coeff_homogeneousComponent]

/-- `jetTrunc d f` decomposes as the sum of `homogeneousPart m f` for $0 \le m \le d$. -/
theorem jetTrunc_eq_sum_homogeneousPart {σ R : Type*} [Finite σ] [CommSemiring R] (d : ℕ)
    (f : MvPowerSeries σ R) :
    jetTrunc d f = ∑ m ∈ Finset.range (d + 1), homogeneousPart m f := by
  ext e
  rw [coeff_jetTrunc, MvPolynomial.coeff_sum]
  by_cases he : e.degree ≤ d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, Finset.sum_eq_single e.degree]
    · simp
    · intro m _ hne
      rw [coeff_homogeneousPart, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le he)) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he, eq_comm]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [coeff_homogeneousPart, ite_eq_right_iff]
    rintro rfl
    exact absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) he

/-- `homogeneousPart m f` is a homogeneous polynomial of degree $m$. -/
theorem isHomogeneous_homogeneousPart {σ R : Type*} [Finite σ] [CommSemiring R] (m : ℕ)
    (f : MvPowerSeries σ R) :
    (homogeneousPart m f).IsHomogeneous m := by
  intro d hd
  rw [coeff_homogeneousPart] at hd
  have hdeg : d.degree = m := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hd
    exact hd rfl
  change Finsupp.weight 1 d = m
  rw [← hdeg, Finsupp.degree_eq_weight_one]
  rfl

/-- When $j < \mathrm{ord}(f)$, the degree-$j$ homogeneous part vanishes. -/
theorem homogeneousPart_eq_zero_of_lt_order {σ R : Type*} [Finite σ] [CommSemiring R]
    {f : MvPowerSeries σ R} {j : ℕ} (hj : (j : ℕ∞) < f.order) :
    homogeneousPart j f = 0 := by
  ext e
  rw [coeff_homogeneousPart]
  change (if e.degree = j then f.coeff e else 0) = 0
  split_ifs with he
  · exact coeff_of_lt_order (he.symm ▸ hj)
  · rfl

/-- When $\mathrm{ord}(f) = m$ ($m \in \mathbb{N}$) and $j < m$, `homogeneousPart j f = 0`. -/
theorem homogeneousPart_eq_zero_of_order_eq {σ R : Type*} [Finite σ] [CommSemiring R]
    {f : MvPowerSeries σ R} {m j : ℕ} (hm : f.order = (m : ℕ∞)) (hjm : j < m) :
    homogeneousPart j f = 0 :=
  homogeneousPart_eq_zero_of_lt_order (hm ▸ Nat.cast_lt.mpr hjm)

/-- When $\mathrm{ord}(f) = m$ ($m \in \mathbb{N}$), the initial form `homogeneousPart m f` is
nonzero. -/
theorem homogeneousPart_ne_zero_of_order_eq {σ R : Type*} [Finite σ] [CommSemiring R]
    {f : MvPowerSeries σ R} {m : ℕ} (hm : f.order = (m : ℕ∞)) :
    homogeneousPart m f ≠ 0 := by
  intro h0
  have hc : ((homogeneousPart m f : MvPolynomial σ R) : MvPowerSeries σ R) = 0 := by simp [h0]
  rw [coe_homogeneousPart] at hc
  exact homogeneousComponent_of_order hm.symm hc

/-- When $\mathrm{ord}(f) = m$ ($m \in \mathbb{N}$), subtracting the initial form
`homogeneousPart m f` raises the order to at least $m + 1$. -/
theorem le_order_sub_homogeneousPart {σ R : Type*} [Finite σ] [CommRing R]
    {f : MvPowerSeries σ R} {m : ℕ} (hm : f.order = (m : ℕ∞)) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (f - (homogeneousPart m f : MvPowerSeries σ R)).order := by
  refine nat_le_order fun e he ↦ ?_
  rw [map_sub, MvPolynomial.coeff_coe, coeff_homogeneousPart]
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, sub_zero]
    exact coeff_of_lt_order (hm ▸ Nat.cast_lt.mpr hlt)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, sub_self]

end HomogeneousPart

/-! ### Concrete `[Nontrivial]` Cusp Witnesses and Sharpness over `ℚ` -/

section Witnesses

/-- **Concrete `[Nontrivial]` cusp perturbation stability witness over $\mathbb{Q}$**:
for the Brieskorn--Pham cusp $f = X_0^3 + X_1^2 \in \mathbb{Q}\llbracket X_0, X_1 \rrbracket$ and
the degree-$5$ perturbation $g = X_0^5$ ($\ge \mu + 2 = 4$), $M(f + g)$ is `[Nontrivial]`,
$J(f + g) = J(f)$, $\mu(f + g) = \mu(f) = 2$, $\mathrm{ord}(f + g) = \mathrm{ord}(f) = 2$,
$j^3(f + g) = X_0^3 + X_1^2$, and $\mathrm{homogeneousPart}_2(f + g) = X_1^2$. -/
theorem exists_cusp_perturbation_stability_witness :
    let f : MvPowerSeries (Fin 2) ℚ := brieskornPham ![3, 2]
    let g : MvPowerSeries (Fin 2) ℚ := (X (0 : Fin 2)) ^ 5
    Nontrivial (MilnorAlgebra (f + g)) ∧
      jacobianIdeal (f + g) = jacobianIdeal f ∧
      milnorNumber f = 2 ∧
      milnorNumber (f + g) = 2 ∧
      f.order = 2 ∧
      (f + g).order = 2 ∧
      jetTrunc 3 (f + g) = (MvPolynomial.X 0) ^ 3 + (MvPolynomial.X 1) ^ 2 ∧
      homogeneousPart 2 (f + g) = (MvPolynomial.X 1) ^ 2 := by
  intro f g
  have ha₀ : ∀ i : Fin 2, ((![3, 2] i : ℕ) : ℚ) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have hμf : milnorNumber f = 2 := by
    rw [milnorNumber_brieskornPham ![3, 2] ha₀, Fin.prod_univ_two]; norm_num
  have hJ : IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℚ) ^ 2 ≤ jacobianIdeal f :=
    maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le (μ := 2) (by rw [hμf]; rfl)
  have hg_ord : ((2 + 2 : ℕ) : ℕ∞) ≤ g.order := by
    refine le_trans (b := (5 : ℕ∞)) (by norm_num) ?_
    exact le_order_pow_of_constantCoeff_eq_zero 5 (constantCoeff_X _)
  have hJ_eq : jacobianIdeal (f + g) = jacobianIdeal f :=
    jacobianIdeal_add_of_order_ge hJ hg_ord
  have hμfg : milnorNumber (f + g) = 2 := by
    rw [milnorNumber_add_of_order_ge hJ hg_ord, hμf]
  have hNontriv : Nontrivial (MilnorAlgebra (f + g)) := by
    refine (Module.length_pos_iff (R := ℚ)).mp ?_
    rw [← milnorNumber_def, hμfg]; norm_num
  have hf_def : f = (X 0 : MvPowerSeries (Fin 2) ℚ) ^ 3 + (X 1) ^ 2 := by
    simp [f, brieskornPham_def, Fin.sum_univ_two]
  have hf_ord : f.order = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, order_eq_nat]
    have h0 : (2 : ℕ∞) ≤ ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ 3).order :=
      le_trans (b := (3 : ℕ∞)) (by norm_num)
        (le_order_pow_of_constantCoeff_eq_zero 3 (constantCoeff_X _))
    have h1 : (2 : ℕ∞) ≤ ((X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2).order :=
      le_order_pow_of_constantCoeff_eq_zero 2 (constantCoeff_X _)
    have hle : (2 : ℕ∞) ≤ f.order := by
      rw [hf_def]; exact le_trans (le_inf h0 h1) min_order_le_add
    refine ⟨⟨Finsupp.single 1 2, ?_, by simp⟩, fun d hd ↦
      coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hle)⟩
    rw [hf_def, map_add, coeff_X_pow, coeff_X_pow]
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 3 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    simp [hne]
  have hfg_ord : (f + g).order = 2 := by
    rw [order_add_of_maximalIdeal_pow_le_jacobianIdeal hJ hg_ord, hf_ord]
  have hjet : jetTrunc 3 (f + g) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3 + (MvPolynomial.X 1) ^ 2 := by
    ext e
    rw [coeff_jetTrunc, map_add, hf_def, map_add]
    have hco0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3).coeff e =
        coeff e ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ 3) := by
      rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow, MvPolynomial.coe_X]
    have hco1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2).coeff e =
        coeff e ((X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2) := by
      rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow, MvPolynomial.coe_X]
    change (if e.degree ≤ 3 then
        coeff e (X 0 ^ 3) + coeff e (X 1 ^ 2) + coeff e g else 0) =
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3).coeff e +
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2).coeff e
    rw [hco0, hco1]
    by_cases he : e.degree ≤ 3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
      have hg0 : coeff e g = 0 := by
        rw [coeff_X_pow, ite_eq_right_iff]
        rintro rfl; simp at he
      rw [hg0, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
      have hx0 : coeff e ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ 3) = 0 := by
        rw [coeff_X_pow, ite_eq_right_iff]; rintro rfl; simp at he
      have hx1 : coeff e ((X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2) = 0 := by
        rw [coeff_X_pow, ite_eq_right_iff]; rintro rfl; simp at he
      rw [hx0, hx1, add_zero]
  have hhom : homogeneousPart 2 (f + g) = (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 := by
    ext e
    rw [coeff_homogeneousPart, map_add, hf_def, map_add]
    have hco1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2).coeff e =
        coeff e ((X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2) := by
      rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow, MvPolynomial.coe_X]
    rw [hco1]
    by_cases he : e.degree = 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
      have hx0 : coeff e ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ 3) = 0 := by
        rw [coeff_X_pow, ite_eq_right_iff]; rintro rfl; simp at he
      have hg0 : coeff e g = 0 := by
        rw [coeff_X_pow, ite_eq_right_iff]; rintro rfl; simp at he
      rw [hx0, hg0, zero_add, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he, eq_comm, coeff_X_pow, ite_eq_right_iff]
      rintro rfl; simp at he
  exact ⟨hNontriv, hJ_eq, hμf, hμfg, hf_ord, hfg_ord, hjet, hhom⟩

/-- **Sharpness witness for the perturbation order threshold**: perturbing the cusp
$f = X_0^3 + X_1^2 \in \mathbb{Q}\llbracket X_0, X_1 \rrbracket$ ($\mu(f) = 2$,
$\mathrm{ord}(f) = 2$) by the degree-$1$ term $h = X_0$ ($\mathrm{ord}(h) = 1 < \mu + 2 = 4$)
changes both the Milnor number (from $2$ to $0$) and the multiplicity (from $2$ to $1$). -/
theorem exists_cusp_perturbation_sharpness_witness :
    let f : MvPowerSeries (Fin 2) ℚ := brieskornPham ![3, 2]
    let h : MvPowerSeries (Fin 2) ℚ := X 0
    milnorNumber f = 2 ∧
      milnorNumber (f + h) = 0 ∧
      f.order = 2 ∧
      (f + h).order = 1 := by
  intro f h
  obtain ⟨_, _, hμf, _, hf_ord, _, _, _⟩ := exists_cusp_perturbation_stability_witness
  have hf_def : f = (X 0 : MvPowerSeries (Fin 2) ℚ) ^ 3 + (X 1) ^ 2 := by
    simp [f, brieskornPham_def, Fin.sum_univ_two]
  have hh_ord : h.order = 1 := by
    simpa [h, X_def] using order_monomial_of_ne_zero (d := Finsupp.single (0 : Fin 2) 1)
      (one_ne_zero (α := ℚ))
  have hfh_ord : (f + h).order = 1 := by
    have hne : f.order ≠ h.order := by rw [hf_ord, hh_ord]; norm_num
    rw [order_add_of_order_ne hne, hf_ord, hh_ord]; rfl
  have hp0 : pderiv (0 : Fin 2) (f + h) = 3 * (X 0) ^ 2 + 1 := by
    change pderiv (0 : Fin 2) (f + X 0) = 3 * (X 0) ^ 2 + 1
    rw [hf_def, map_add, map_add, pderiv_pow, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide)]
    norm_num
  have hunit : IsUnit (pderiv (0 : Fin 2) (f + h)) := by
    rw [isUnit_iff_constantCoeff, hp0, map_add, map_mul, map_pow, constantCoeff_X, map_one]
    norm_num
  have hJ_top : jacobianIdeal (f + h) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (RingTheory.derivation_mem_jacobianIdeal _ (f + h) 0) hunit
  have hsub : Subsingleton (MilnorAlgebra (f + h)) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := RingTheory.mkMilnor_surjective _ (f + h) x
    obtain ⟨b, rfl⟩ := RingTheory.mkMilnor_surjective _ (f + h) y
    have ha_mem : a ∈ jacobianIdeal (f + h) := by rw [hJ_top]; trivial
    have hb_mem : b ∈ jacobianIdeal (f + h) := by rw [hJ_top]; trivial
    have ha0 : mkMilnor (f + h) a = 0 := RingTheory.mkMilnor_eq_zero_iff.mpr ha_mem
    have hb0 : mkMilnor (f + h) b = 0 := RingTheory.mkMilnor_eq_zero_iff.mpr hb_mem
    rw [ha0, hb0]
  have hμfh : milnorNumber (f + h) = 0 := by
    rw [milnorNumber_def]
    exact Module.length_eq_zero_iff.mpr hsub
  exact ⟨hμf, hμfh, hf_ord, hfh_ord⟩

end Witnesses

end MvPowerSeries
