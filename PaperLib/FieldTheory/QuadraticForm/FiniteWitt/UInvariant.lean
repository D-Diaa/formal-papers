module

public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel

import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Kaplansky's General $u$-Invariant and Universal Binary Capacity over Finite Fields

This module develops Kaplansky's general $u$-invariant `Field.uInvariant` for fields of arbitrary
characteristic, evaluates `Field.uInvariant` over algebraically closed fields (`1`), formally real
fields (`⊤`), and finite fields (`2` in all characteristics via Chevalley–Warning and irreducible
quadratic norm forms), proves universal binary diagonal and regular quadratic-form representation
over finite fields of odd characteristic, and evaluates the Pythagoras number
(`Ring.pythagorasNumber`) and level (`Ring.stufe`) over finite fields and fields of characteristic
$2$.

## Main declarations

- `Field.uInvariant`, `Field.uInvariant_def`, `Field.exists_anisotropic_finrank_eq_iff`,
  `Field.one_le_uInvariant`, `Field.le_uInvariant_of_anisotropic`,
  `Field.not_anisotropic_of_uInvariant_lt_finrank`, `Field.uInvariant_le_iff`,
  `RingEquiv.uInvariant_eq`: Kaplansky's general $u$-invariant in `ℕ∞`, coordinate-free dimension
  characterization, isotropy bounds, and invariance under ring isomorphism.
- `Field.uInvariant_of_isAlgClosed`, `Field.uInvariant_of_isFormallyReal`: fundamental values
  `Field.uInvariant K = 1` for algebraically closed fields (in arbitrary characteristic) and
  `Field.uInvariant K = ⊤` for formally real fields.
- `QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three`,
  `QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three`,
  `QuadraticForm.exists_anisotropic_fin_two_of_finite`, `Field.uInvariant_of_finite`:
  characteristic-free Chevalley–Warning isotropy in dimension at least $3$, existence of an
  anisotropic binary quadratic form, and `Field.uInvariant K = 2` over any finite field.
- `FiniteField.exists_mul_sq_add_mul_sq_eq`, `FiniteField.exists_sq_add_sq_eq`,
  `FiniteField.not_forall_isSquare`, `FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one`,
  `FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three`,
  `QuadraticForm.surjective_of_finite_of_finrank_eq_two`,
  `QuadraticForm.mem_unitValueSet_of_finite_of_finrank_eq_two`: universal binary capacity,
  sums of two squares, and the `-1` square modulo $4$ dichotomy over finite fields of odd
  characteristic.
- `Ring.pythagorasNumber_of_finite`, `Ring.stufe_of_finite_of_natCard_mod_four_eq_one`,
  `Ring.stufe_of_finite_of_not_isSquare_neg_one`,
  `Ring.stufe_of_finite_of_natCard_mod_four_eq_three`, `Ring.stufe_of_finite_eq_one_or_two`,
  `Ring.stufe_of_finite_eq_one_iff`, `Ring.stufe_of_finite_eq_two_iff`, `Ring.stufe_of_charTwo`,
  `Ring.pythagorasNumber_of_charTwo`: Pythagoras number `p(K) = 2` and level `s(K) ∈ {1, 2}` modulo
  $4$ over finite fields of odd characteristic (with `TauCeti.kaplanskyRadical_eq_top_of_finite`
  re-exported from `PaperLib.NumberTheory.HilbertSymbol.KaplanskyRadical`), plus `s(K) = 1` and
  `p(K) = 1` in characteristic $2$.
- `Field.uInvariant_zmod_two`: concrete characteristic-$2$ finite-field witness over `ZMod 2`.
-/

public section

open QuadraticMap TauCeti

/-! ### Kaplansky's general $u$-invariant -/

section UInvariant

universe u v

/-- **The general $u$-invariant of a field**: the supremum in `ℕ∞` of the dimensions
$m \in \mathbb{N}$ for which $K^m$ admits an anisotropic quadratic form. This definition applies in
arbitrary characteristic without nondegeneracy assumptions. -/
noncomputable def Field.uInvariant (K : Type u) [Field K] : ℕ∞ :=
  sSup {(n : ℕ∞) | ∃ (m : ℕ) (Q : QuadraticForm K (Fin m → K)), (m : ℕ∞) = n ∧ Q.Anisotropic}

/-- Definitional expansion of `Field.uInvariant` as a supremum in `ℕ∞`. -/
theorem Field.uInvariant_def (K : Type u) [Field K] :
    Field.uInvariant K =
      sSup {(n : ℕ∞) | ∃ (m : ℕ) (Q : QuadraticForm K (Fin m → K)),
        (m : ℕ∞) = n ∧ Q.Anisotropic} :=
  Field.uInvariant.eq_def K

/-- An anisotropic quadratic form on a finite-dimensional $K$-vector space $V$ of dimension $m$
exists if and only if an anisotropic quadratic form exists on $K^m$. -/
theorem Field.exists_anisotropic_finrank_eq_iff {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m : ℕ}
    (hV : Module.finrank K V = m) :
    (∃ Q : QuadraticForm K V, Q.Anisotropic) ↔
      ∃ Q : QuadraticForm K (Fin m → K), Q.Anisotropic := by
  let e : V ≃ₗ[K] (Fin m → K) := (Module.finBasisOfFinrankEq K V hV).equivFun
  constructor
  · rintro ⟨Q, hQ⟩
    have heq : Q.Equivalent (Q.comp e.symm.toLinearMap) :=
      ⟨isometryEquivOfCompLinearEquiv Q e.symm⟩
    exact ⟨Q.comp e.symm.toLinearMap, heq.anisotropic_iff.mp hQ⟩
  · rintro ⟨Q, hQ⟩
    have heq : Q.Equivalent (Q.comp e.toLinearMap) :=
      ⟨isometryEquivOfCompLinearEquiv Q e⟩
    exact ⟨Q.comp e.toLinearMap, heq.anisotropic_iff.mp hQ⟩

/-- On any finite-dimensional $K$-vector space $V$ carrying an anisotropic quadratic form,
`Module.finrank K V` is bounded above by `Field.uInvariant K`. -/
theorem Field.le_uInvariant_of_anisotropic {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.Anisotropic) :
    (Module.finrank K V : ℕ∞) ≤ Field.uInvariant K := by
  obtain ⟨Q', hQ'⟩ := (Field.exists_anisotropic_finrank_eq_iff (K := K) (V := V) rfl).mp ⟨Q, hQ⟩
  exact le_sSup ⟨Module.finrank K V, Q', rfl, hQ'⟩

/-- Any quadratic form on a $K$-vector space $V$ whose finite rank strictly exceeds
`Field.uInvariant K` is isotropic. Note that `(Field.uInvariant K) < (Module.finrank K V : ℕ∞)`
forces `Module.finrank K V > 0`, hence `FiniteDimensional K V` automatically. -/
theorem Field.not_anisotropic_of_uInvariant_lt_finrank {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hlt : Field.uInvariant K < (Module.finrank K V : ℕ∞)) :
    ¬ Q.Anisotropic := by
  have hpos : 0 < Module.finrank K V := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero] at hlt
    exact not_lt_bot hlt
  have : FiniteDimensional K V := Module.finite_of_finrank_pos hpos
  exact fun hQ ↦ not_le_of_gt hlt (Field.le_uInvariant_of_anisotropic hQ)

/-- Upper-bound characterization of `Field.uInvariant K`: for any $b \in \mathbb{N}\cup\{\infty\}$,
`Field.uInvariant K ≤ b` if and only if every $m \in \mathbb{N}$ admitting an anisotropic quadratic
form on $K^m$ satisfies $(m : \mathbb{N}_\infty) \le b$. -/
theorem Field.uInvariant_le_iff {K : Type u} [Field K] {b : ℕ∞} :
    Field.uInvariant K ≤ b ↔
      ∀ (m : ℕ) (Q : QuadraticForm K (Fin m → K)), Q.Anisotropic → (m : ℕ∞) ≤ b := by
  rw [Field.uInvariant_def, sSup_le_iff]
  constructor
  · intro h m Q hQ
    exact h (m : ℕ∞) ⟨m, Q, rfl, hQ⟩
  · rintro h _ ⟨m, Q, rfl, hQ⟩
    exact h m Q hQ

/-- Over any field $K$ (of arbitrary characteristic), the rank-one squaring form on $K^1$ is
anisotropic, so $1 \le u(K)$. -/
theorem Field.one_le_uInvariant (K : Type u) [Field K] :
    (1 : ℕ∞) ≤ Field.uInvariant K := by
  have haniso : (QuadraticMap.weightedSumSquares K (1 : Fin 1 → K)).Anisotropic := fun x hx ↦ by
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, Pi.one_apply, smul_eq_mul,
      one_mul, mul_self_eq_zero] at hx
    ext i; fin_cases i; exact hx
  simpa using Field.le_uInvariant_of_anisotropic haniso

private def mapCoordRingEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S] {m : ℕ}
    (e : R ≃+* S) (Q : QuadraticForm R (Fin m → R)) : QuadraticForm S (Fin m → S) :=
  let pull (w : Fin m → S) : Fin m → R := fun i ↦ e.symm (w i)
  have hadd (u v : Fin m → S) : pull (u + v) = pull u + pull v := by ext i; simp [pull]
  have hsmul (s : S) (y : Fin m → S) : pull (s • y) = e.symm s • pull y := by ext i; simp [pull]
  have hpol (u v : Fin m → S) :
      QuadraticMap.polar (fun w ↦ e (Q (pull w))) u v =
        e (QuadraticMap.polar Q (pull u) (pull v)) := by
    simp only [QuadraticMap.polar, hadd, map_sub]
  QuadraticMap.ofPolar (fun y ↦ e (Q (pull y)))
    (fun s y ↦ by
      rw [hsmul, Q.map_smul, smul_eq_mul, map_mul, map_mul, e.apply_symm_apply, smul_eq_mul])
    (fun y y' z ↦ by rw [hpol, hpol, hpol, hadd, QuadraticMap.polar_add_left, map_add])
    (fun s y z ↦ by
      rw [hpol, hpol, hsmul, QuadraticMap.polar_smul_left, smul_eq_mul, map_mul,
        e.apply_symm_apply, smul_eq_mul])

private lemma anisotropic_mapCoordRingEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {m : ℕ} (e : R ≃+* S) {Q : QuadraticForm R (Fin m → R)} (hQ : Q.Anisotropic) :
    (mapCoordRingEquiv e Q).Anisotropic := by
  intro y hy
  simp only [mapCoordRingEquiv, QuadraticMap.ofPolar_apply] at hy
  have h0 := hQ (fun i ↦ e.symm (y i)) (e.injective (hy.trans e.map_zero.symm))
  ext i
  simpa using congrArg e (congrFun h0 i)

/-- Ring-isomorphic fields have equal $u$-invariants. -/
theorem RingEquiv.uInvariant_eq {K : Type u} {L : Type v} [Field K] [Field L] (e : K ≃+* L) :
    Field.uInvariant K = Field.uInvariant L := by
  refine le_antisymm (Field.uInvariant_le_iff.mpr fun m Q hQ ↦ ?_)
    (Field.uInvariant_le_iff.mpr fun m Q hQ ↦ ?_)
  · simpa using Field.le_uInvariant_of_anisotropic (anisotropic_mapCoordRingEquiv e hQ)
  · simpa using Field.le_uInvariant_of_anisotropic (anisotropic_mapCoordRingEquiv e.symm hQ)

end UInvariant

/-! ### Fundamental values of $u(K)$: algebraically closed, formally real, and finite fields -/

section FundamentalUInvariantValues

private lemma not_anisotropic_fin_two_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (Q : QuadraticForm K (Fin 2 → K)) : ¬ Q.Anisotropic := by
  intro hQ
  by_cases ha : Q ![1, 0] = 0
  · exact one_ne_zero (congrFun (hQ ![1, 0] ha) 0)
  · set b := QuadraticMap.polar Q ![1, 0] ![0, 1]
    set c := Q ![0, 1]
    let p : Polynomial K :=
      Polynomial.C (Q ![1, 0]) * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    have hp_deg : p.degree = 2 := by dsimp [p]; compute_degree!
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by rw [hp_deg]; decide)
    have hQr : Q ![r, 1] = 0 := by
      have hv : (![r, 1] : Fin 2 → K) = r • ![1, 0] + ![0, 1] := by ext i; fin_cases i <;> simp
      rw [hv, QuadraticMap.map_add (⇑Q), Q.map_smul, QuadraticMap.polar_smul_left]
      rw [Polynomial.IsRoot.def] at hr
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hr
      dsimp only [b, c] at hr
      rw [smul_eq_mul, smul_eq_mul]; linear_combination hr
    exact one_ne_zero (congrFun (hQ ![r, 1] hQr) 1)

/-- Over any algebraically closed field $K$ (of arbitrary characteristic, including
$\mathrm{char}(K) = 2$), $u(K) = 1$. -/
@[simp]
theorem Field.uInvariant_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    Field.uInvariant K = 1 := by
  refine le_antisymm (Field.uInvariant_le_iff.mpr fun m Q hQ ↦ ?_) (Field.one_le_uInvariant K)
  by_contra! hgt
  have hm : 2 ≤ m := Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
  let emb := Function.ExtendByZero.linearMap K K (Fin.castLE hm)
  have hrep : (Q.comp emb).IsRepresentedBy Q :=
    (QuadraticMap.isRepresentedBy_iff _ _).mpr
      ⟨emb, Function.extend_injective (Fin.strictMono_castLE hm).injective 0, fun _ ↦ rfl⟩
  exact hrep.not_anisotropic (not_anisotropic_fin_two_of_isAlgClosed (Q.comp emb)) hQ

/-- Over any formally real field $K$, the standard sum of $n$ squares on $K^n$ is anisotropic for
every $n \in \mathbb{N}$, so $u(K) = \infty$. -/
@[simp]
theorem Field.uInvariant_of_isFormallyReal (K : Type*) [Field K] [IsFormallyReal K] :
    Field.uInvariant K = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_ne fun a ha ↦ ?_
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha.ne
  suffices ((n + 1 : ℕ) : ℕ∞) ≤ Field.uInvariant K from
    ne_of_lt (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) this)
  have haniso : (QuadraticMap.weightedSumSquares K (1 : Fin (n + 1) → K)).Anisotropic := by
    intro x hx
    ext i
    rw [QuadraticMap.weightedSumSquares_apply] at hx
    have hi : x i * x i = 0 := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (x i))
      (IsSumSq.sum fun j _ ↦ IsSumSq.mul_self (x j))
      ((Finset.add_sum_erase Finset.univ (fun j ↦ x j * x j) (Finset.mem_univ i)).trans
        (by simpa using hx))
    exact mul_self_eq_zero.mp hi
  simpa using Field.le_uInvariant_of_anisotropic haniso

private lemma exists_ne_zero_eq_zero_fin_three_of_finite {K : Type*} [Field K] [Finite K]
    (Q : QuadraticForm K (Fin 3 → K)) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ Q v = 0 := by
  cases nonempty_fintype K
  classical
  let b := Pi.basisFun K (Fin 3)
  let c : Fin 3 → Fin 3 → K := fun i j ↦ Q.toBilin b (Pi.single i 1) (Pi.single j 1)
  let f : MvPolynomial (Fin 3) K :=
    ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (c i j) * MvPolynomial.X i * MvPolynomial.X j
  have heval : ∀ x : Fin 3 → K, MvPolynomial.eval x f = Q x := fun x ↦ by
    have hQ : Q x = ∑ i : Fin 3, ∑ j : Fin 3, c i j * x i * x j := by
      conv_lhs =>
        rw [← Q.toQuadraticMap_toBilin b, LinearMap.BilinMap.toQuadraticMap_apply, ← b.sum_repr x]
      rw [LinearMap.map_sum₂]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.map_smul₂, map_smul, Pi.basisFun_repr, Pi.basisFun_repr, Pi.basisFun_apply,
        Pi.basisFun_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [c, b]; ring
    rw [hQ]; simp only [f, map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hdeg : f.totalDegree < Fintype.card (Fin 3) := by
    have hle : f.totalDegree ≤ 2 :=
      MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
          (MvPolynomial.totalDegree_mul _ _).trans <|
            (Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl).trans <| by
              rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X,
                MvPolynomial.totalDegree_X]
    simpa using Nat.lt_succ_of_le hle
  let p := ringChar K
  have hdvd := char_dvd_card_solutions (K := K) p hdeg
  let sol₀ : {x : Fin 3 → K // MvPolynomial.eval x f = 0} := ⟨0, by rw [heval, map_zero]⟩
  have hone_lt : 1 < Fintype.card {x : Fin 3 → K // MvPolynomial.eval x f = 0} :=
    (CharP.char_is_prime K p).one_lt.trans_le
      (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨sol₀⟩) hdvd)
  obtain ⟨⟨v, hv⟩, hv_ne⟩ := Fintype.exists_ne_of_one_lt_card hone_lt sol₀
  exact ⟨v, fun h0 ↦ hv_ne (Subtype.ext h0), by rwa [← heval]⟩

/-- **Chevalley–Warning Isotropy over Finite Fields**: Over any finite field $K$ (of arbitrary
characteristic, including $\mathrm{char}(K) = 2$), every quadratic form on a $K$-vector space $V$
with $3 \le \mathrm{finrank}_K V$ admits a nonzero isotropic vector. -/
theorem QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three {K V : Type*}
    [Field K] [Finite K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hV : 3 ≤ Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis K V
  let emb : (Fin 3 → K) →ₗ[K] V :=
    b.equivFun.symm.toLinearMap.comp (Function.ExtendByZero.linearMap K K (Fin.castLE hV))
  have hemb_inj : Function.Injective emb :=
    b.equivFun.symm.injective.comp
      (Function.extend_injective (Fin.strictMono_castLE hV).injective 0)
  obtain ⟨u, hu_ne, hu_zero⟩ := exists_ne_zero_eq_zero_fin_three_of_finite (Q.comp emb)
  exact ⟨emb u, fun h0 ↦ hu_ne (hemb_inj (h0.trans emb.map_zero.symm)), hu_zero⟩

/-- Over any finite field $K$ (of arbitrary characteristic, including $\mathrm{char}(K) = 2$), no
quadratic form on a $K$-vector space $V$ with $3 \le \mathrm{finrank}_K V$ is anisotropic. -/
theorem QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three {K V : Type*}
    [Field K] [Finite K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hV : 3 ≤ Module.finrank K V) :
    ¬ Q.Anisotropic := fun hQ ↦ by
  obtain ⟨v, hv_ne, hv0⟩ :=
    QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three Q hV
  exact hv_ne (hQ v hv0)

/-- Over every finite field $K$ (of arbitrary characteristic, including $\mathrm{char}(K) = 2$),
there exists an anisotropic binary quadratic form on $K^2$, constructed from the homogenized
coefficients of a monic irreducible quadratic polynomial over $K$. -/
theorem QuadraticForm.exists_anisotropic_fin_two_of_finite (K : Type*) [Field K] [Finite K] :
    ∃ Q : QuadraticForm K (Fin 2 → K), Q.Anisotropic := by
  obtain ⟨g, hg_monic, hg_irr, hg_deg⟩ :=
    TauCeti.exists_monic_irreducible_natDegree_eq K 2 (by decide)
  let b : K := g.coeff 1
  let c : K := g.coeff 0
  have hg_eq : g = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [c]
    · simp [b]
    · have h2 : g.coeff 2 = 1 := by rw [← hg_deg]; exact hg_monic
      simp [h2]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 3)]
  let Q : QuadraticForm K (Fin 2 → K) :=
    QuadraticMap.ofPolar (fun x ↦ x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2)
      (fun a x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun x x' y ↦ by simp only [QuadraticMap.polar, Pi.add_apply]; ring)
      (fun a x y ↦ by
        simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  refine ⟨Q, fun x hx ↦ ?_⟩
  simp only [Q, QuadraticMap.ofPolar_apply] at hx
  have hx1 : x 1 = 0 := by
    by_contra hx1
    have hroot : g.IsRoot (x 0 / x 1) := by
      rw [Polynomial.IsRoot.def, hg_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      field_simp; linear_combination hx
    rcases (Polynomial.irreducible_X_sub_C (x 0 / x 1)).dvd_symm hg_irr
      (Polynomial.dvd_iff_isRoot.mpr hroot) with ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h0 ↦
      Polynomial.X_sub_C_ne_zero (x 0 / x 1) (by rwa [h0, mul_zero] at hu)
    have hdeg1 := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_mul hg_irr.ne_zero hu0, hg_deg] at hdeg1
    omega
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by simpa [hx1] using hx)
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- Over every finite field $K$ (of arbitrary characteristic, including $\mathrm{char}(K) = 2$),
Kaplansky's $u$-invariant equals $2$. -/
@[simp]
theorem Field.uInvariant_of_finite (K : Type*) [Field K] [Finite K] :
    Field.uInvariant K = 2 := by
  refine le_antisymm (Field.uInvariant_le_iff.mpr fun m Q hQ ↦ ?_) ?_
  · by_contra! hgt
    have hm : 3 ≤ m := Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
    exact QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three Q
      (by simpa [Module.finrank_fin_fun] using hm) hQ
  · obtain ⟨Q, hQ⟩ := QuadraticForm.exists_anisotropic_fin_two_of_finite K
    simpa using Field.le_uInvariant_of_anisotropic hQ

end FundamentalUInvariantValues

/-! ### Universal binary representation and classification in odd characteristic -/

section OddCharacteristicFiniteFields

private lemma ringChar_ne_two_of_invertible_two {K : Type*} [Field K] [Invertible (2 : K)] :
    ringChar K ≠ 2 :=
  fun h ↦ not_ringChar_dvd_of_invertible (R := K) (t := 2) h.dvd

/-- Over any finite field $K$, $-1$ is not a square in $K$ if and only if
$|K| \equiv 3 \pmod{4}$. -/
theorem FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three {K : Type*}
    [Field K] [Finite K] :
    ¬ IsSquare (-1 : K) ↔ Nat.card K % 4 = 3 := by
  cases nonempty_fintype K
  rw [_root_.FiniteField.isSquare_neg_one_iff, not_ne_iff, Nat.card_eq_fintype_card]

section UniversalBinary

variable {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]

/-- **Universal Binary Diagonal Representation over Finite Fields**: Over a finite field $K$ with
$2 \in K^\times$, for any units $a, b \in K^\times$ and any scalar $c \in K$, there exist
$x, y \in K$ with $a x^2 + b y^2 = c$. -/
theorem FiniteField.exists_mul_sq_add_mul_sq_eq (a b : Kˣ) (c : K) :
    ∃ x y : K, (a : K) * x ^ 2 + (b : K) * y ^ 2 = c := by
  cases nonempty_fintype K
  have hodd : Fintype.card K % 2 = 1 :=
    _root_.FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_invertible_two (K := K))
  let f : Polynomial K := Polynomial.C (a : K) * Polynomial.X ^ 2
  let g : Polynomial K := Polynomial.C (b : K) * Polynomial.X ^ 2 - Polynomial.C c
  have hf : f.degree = 2 := by dsimp [f]; compute_degree!
  have hg : g.degree = 2 := by dsimp [g]; compute_degree!
  obtain ⟨x, y, hxy⟩ := _root_.FiniteField.exists_root_sum_quadratic hf hg hodd
  refine ⟨x, y, ?_⟩
  simp only [f, g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] at hxy
  linear_combination hxy

/-- Every element of a finite field $K$ with $2 \in K^\times$ is a sum of two squares in $K$. -/
theorem FiniteField.exists_sq_add_sq_eq (c : K) :
    ∃ x y : K, x ^ 2 + y ^ 2 = c := by
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_mul_sq_add_mul_sq_eq (1 : Kˣ) (1 : Kˣ) c
  exact ⟨x, y, by simpa using hxy⟩

/-- Over a finite field $K$ with $2 \in K^\times$, not every element of $K$ is a square
(witnessing $p(K) = 2 > 1$). -/
theorem FiniteField.not_forall_isSquare : ¬ ∀ c : K, IsSquare c := by
  obtain ⟨c, hc⟩ :=
    _root_.FiniteField.exists_nonsquare (ringChar_ne_two_of_invertible_two (K := K))
  exact fun h ↦ hc (h c)

/-- Over a finite field $K$ with $2 \in K^\times$, $-1$ is a square in $K$ if and only if
$|K| \equiv 1 \pmod{4}$. -/
theorem FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one :
    IsSquare (-1 : K) ↔ Nat.card K % 4 = 1 := by
  cases nonempty_fintype K
  have hodd : Fintype.card K % 2 = 1 :=
    _root_.FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_invertible_two (K := K))
  rw [_root_.FiniteField.isSquare_neg_one_iff, Nat.card_eq_fintype_card]
  omega

/-- **Universal Capacity of Regular Binary Forms**: Over a finite field $K$ with $2 \in K^\times$,
every regular binary quadratic form $Q$ on a $2$-dimensional $K$-vector space $V$ is surjective. -/
theorem QuadraticForm.surjective_of_finite_of_finrank_eq_two {V : Type*}
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hV : Module.finrank K V = 2) :
    Function.Surjective Q := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  intro c
  obtain ⟨⟨n, w⟩, ⟨e⟩⟩ := exists_presentedForm_equivalent Q hQ
  have hn : n = 2 := by simpa [hV] using e.toLinearEquiv.finrank_eq.symm
  subst hn
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_mul_sq_add_mul_sq_eq (w 0) (w 1) c
  refine ⟨e.symm ![x, y], ?_⟩
  rw [← e.map_app (e.symm ![x, y]), e.apply_symm_apply, presentedForm_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hxy

/-- Over a finite field $K$ with $2 \in K^\times$, every unit $c \in K^\times$ belongs to the unit
value set $D_K(Q)$ of any regular binary quadratic form $Q$. -/
theorem QuadraticForm.mem_unitValueSet_of_finite_of_finrank_eq_two {V : Type*}
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hV : Module.finrank K V = 2) (c : Kˣ) :
    c ∈ Q.unitValueSet := by
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
  exact QuadraticForm.surjective_of_finite_of_finrank_eq_two Q hQ hV (c : K)

/-- Over a finite field $K$ with $2 \in K^\times$, the Pythagoras number equals $2$. -/
@[simp]
theorem Ring.pythagorasNumber_of_finite : Ring.pythagorasNumber K = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.pythagorasNumber_eq_nat_iff]
  refine ⟨by omega, fun c _ ↦ ?_, fun k hk1 hk2 hsub ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := FiniteField.exists_sq_add_sq_eq c
    exact Ring.mem_sumSqBounded_two_iff.mpr ⟨x, y, hxy.symm⟩
  · obtain rfl : k = 1 := by omega
    exact FiniteField.not_forall_isSquare (K := K) fun c ↦ by
      obtain ⟨x, y, rfl⟩ := FiniteField.exists_sq_add_sq_eq c
      exact Ring.mem_sumSqBounded_one_iff.mp (hsub (Subsemiring.mem_sumSq.mpr
        ((IsSquare.sq x).isSumSq.add (IsSquare.sq y).isSumSq)))

/-- Over a finite field $K$ with $2 \in K^\times$ and $|K| \equiv 1 \pmod{4}$, the level satisfies
$s(K) = 1$. -/
theorem Ring.stufe_of_finite_of_natCard_mod_four_eq_one (h : Nat.card K % 4 = 1) :
    Ring.stufe K = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.mpr
    (FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one.mpr h)

/-- Over a finite field $K$ with $2 \in K^\times$ and $-1 \notin (K^\times)^2$, the level satisfies
$s(K) = 2$. -/
theorem Ring.stufe_of_finite_of_not_isSquare_neg_one (h : ¬ IsSquare (-1 : K)) :
    Ring.stufe K = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_eq_nat_iff]
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_sq_add_sq_eq (-1 : K)
  refine ⟨by omega, Ring.mem_sumSqBounded_two_iff.mpr ⟨x, y, hxy.symm⟩, fun k hk1 hk2 hmem ↦ ?_⟩
  obtain rfl : k = 1 := by omega
  exact h (Ring.mem_sumSqBounded_one_iff.mp hmem)

/-- Over a finite field $K$ with $2 \in K^\times$ and $|K| \equiv 3 \pmod{4}$, the level satisfies
$s(K) = 2$. -/
theorem Ring.stufe_of_finite_of_natCard_mod_four_eq_three (h : Nat.card K % 4 = 3) :
    Ring.stufe K = 2 :=
  Ring.stufe_of_finite_of_not_isSquare_neg_one
    (FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three.mpr h)

/-- Over a finite field $K$ with $2 \in K^\times$, either $-1$ is a square and $s(K) = 1$, or $-1$
is a nonsquare and $s(K) = 2$. -/
theorem Ring.stufe_of_finite_eq_one_or_two :
    (IsSquare (-1 : K) ∧ Ring.stufe K = 1) ∨ (¬ IsSquare (-1 : K) ∧ Ring.stufe K = 2) := by
  by_cases h : IsSquare (-1 : K)
  · exact Or.inl ⟨h, Ring.stufe_eq_one_iff_isSquare_neg_one.mpr h⟩
  · exact Or.inr ⟨h, Ring.stufe_of_finite_of_not_isSquare_neg_one h⟩

/-- Over a finite field $K$ with $2 \in K^\times$, the level equals $1$ if and only if
$|K| \equiv 1 \pmod{4}$. -/
@[simp]
theorem Ring.stufe_of_finite_eq_one_iff :
    Ring.stufe K = 1 ↔ Nat.card K % 4 = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.trans
    FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one

/-- Over a finite field $K$ with $2 \in K^\times$, the level equals $2$ if and only if
$|K| \equiv 3 \pmod{4}$. -/
@[simp]
theorem Ring.stufe_of_finite_eq_two_iff :
    Ring.stufe K = 2 ↔ Nat.card K % 4 = 3 := by
  rw [← FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three]
  exact ⟨fun h2 hsq ↦ absurd ((Ring.stufe_eq_one_iff_isSquare_neg_one.mpr hsq).symm.trans h2)
    (by decide), Ring.stufe_of_finite_of_not_isSquare_neg_one⟩

end UniversalBinary

/-- Over any field $K$ of characteristic $2$, $-1 = 1 = 1^2$, so the level satisfies $s(K) = 1$. -/
@[simp]
theorem Ring.stufe_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    Ring.stufe K = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.mpr (by rw [CharTwo.neg_eq]; exact IsSquare.one)

/-- Over any field $K$ of characteristic $2$, every sum of squares is a square, so the Pythagoras
number satisfies $p(K) = 1$. -/
@[simp]
theorem Ring.pythagorasNumber_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    Ring.pythagorasNumber K = 1 :=
  isPythagorean_iff_pythagorasNumber_eq_one.mp inferInstance

end OddCharacteristicFiniteFields

/-! ### Characteristic-$2$ finite-field witness -/

section ConcreteWitnesses

/-- Characteristic-$2$ finite-field witness: `Field.uInvariant (ZMod 2) = 2`. -/
theorem Field.uInvariant_zmod_two : Field.uInvariant (ZMod 2) = 2 :=
  Field.uInvariant_of_finite (ZMod 2)

end ConcreteWitnesses

end
