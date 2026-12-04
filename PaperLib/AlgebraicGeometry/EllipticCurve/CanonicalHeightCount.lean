module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX

import PaperLib.NumberTheory.DiophantineApproximation.KamiennyMerelTorsion
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Canonical-Height Coset Counting on Elliptic Curves

This module develops (under standard Lean axioms) coset-packing upper bounds for sublevel sets of
quadratic forms on finitely generated abelian groups and specializes them to the Néron–Tate
canonical height and the naïve height on elliptic curves over number fields.

Given a finitely generated additive commutative group `G` of rank `r = Module.finrank ℤ G` and a
nonnegative quadratic function `q : G → ℝ` satisfying the parallelogram law, quadratic scaling
`q (m • x) = m² q(x)`, and a positive lower bound `δ > 0` on non-torsion elements, the structure
theorem `G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G` yields a projection `G → (Fin r → ZMod m)`
with `m = ⌊2 √(T / δ)⌋₊ + 1`. Any two points `P, Q` with `q P, q Q ≤ T` in the same mod-`m` fiber
satisfy `q (P - Q) ≤ 4 T < m² δ`, forcing `P - Q ∈ AddCommGroup.torsion G`. Consequently,
`{P : G | q P ≤ T}` embeds into `(Fin r → ZMod m) × AddCommGroup.torsion G` and has cardinality at
most `#(AddCommGroup.torsion G) · (⌊2 √(T / δ)⌋₊ + 1)^r`, which is bounded above by
`#(AddCommGroup.torsion G) · (1 + 2 √(T / δ))^r`.

## Main declarations

* **Under standard Lean axioms, lattice-coset counting (`AddCommGroup`)**:
  `AddCommGroup.quadratic_eq_zero_of_isOfFinAddOrder`,
  `AddCommGroup.quadratic_add_of_isOfFinAddOrder`,
  `AddCommGroup.finite_and_ncard_quadratic_le`,
  `AddCommGroup.finite_and_ncard_quadratic_le_real`,
  `AddCommGroup.finite_and_ncard_le_torsion_of_finrank_eq_zero`.
* **Under standard Lean axioms, elliptic-curve canonical-height and naïve-height counting
  (`WeierstrassCurve`)**:
  `WeierstrassCurve.finite_and_ncard_canonicalHeight_le_nat`,
  `WeierstrassCurve.finite_and_ncard_canonicalHeight_le`,
  `WeierstrassCurve.finite_and_ncard_naiveHeight_le_of_abs_sub_le`,
  `WeierstrassCurve.finite_and_ncard_naiveHeight_le`,
  `WeierstrassCurve.ncard_canonicalHeight_le_of_rank_zero`.
* **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
  `AddCommGroup.finite_and_ncard_int_sq_le`,
  `AddCommGroup.infinite_int_const_zero_le`,
  `AddCommGroup.infinite_finsupp_sum_sq_le_one`,
  `WeierstrassCurve.curveX3SubX_zero_and_pointZero_mem_canonicalHeight_le_zero`.
-/

public section

/-! ### standard Lean axioms Abstract Mordell–Weil Lattice-Coset Counting -/

namespace AddCommGroup

section PrivateHelpers

private def moduleTorsionAddEquiv {G : Type*} [AddCommGroup G] :
    Submodule.torsion ℤ G ≃+ AddCommGroup.torsion G where
  toFun x := ⟨x.1, (SetLike.ext_iff.mp Submodule.torsion_int x.1).mp x.2⟩
  invFun x := ⟨x.1, (SetLike.ext_iff.mp Submodule.torsion_int x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma finrank_prod_int {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N] :
    Module.finrank ℤ (M × N) = Module.finrank ℤ M + Module.finrank ℤ N := by
  let π : M × N →ₗ[ℤ] M := LinearMap.fst ℤ M N
  have hrn : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) +
      Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ (M × N) :=
    (LinearMap.ker π).finrank_quotient_add_finrank
  have hq : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) = Module.finrank ℤ M :=
    (π.quotKerEquivOfSurjective Prod.fst_surjective).finrank_eq
  have hk : Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ N := by
    rw [LinearMap.ker_fst]
    exact LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R := ℤ) (M := M) (M₂ := N))
  omega

private lemma finite_torsion_of_fg (G : Type*) [AddCommGroup G] [hG : AddGroup.FG G] :
    Finite (AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  have : Module.Finite ℤ (Submodule.torsion ℤ G) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hfin : Finite (Submodule.torsion ℤ G) :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ G)
      (Submodule.torsion_isTorsion (R := ℤ) (M := G))
  exact Finite.of_equiv _ (moduleTorsionAddEquiv (G := G)).toEquiv

private lemma nonempty_addEquiv_fin_finrank_prod_torsion (G : Type*) [AddCommGroup G]
    [hG : AddGroup.FG G] :
    Nonempty (G ≃+ (Fin (Module.finrank ℤ G) → ℤ) × AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  obtain ⟨r, ⟨g⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G ⧸ Submodule.torsion ℤ G)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id
    (Submodule.torsion ℤ G).mkQ_surjective
  have hexact : LinearMap.range (Submodule.torsion ℤ G).subtype =
      LinearMap.ker (Submodule.torsion ℤ G).mkQ := by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  let e₁ : G ≃ₗ[ℤ] Submodule.torsion ℤ G × (G ⧸ Submodule.torsion ℤ G) :=
    (lequivProdOfRightSplitExact (Submodule.torsion ℤ G).injective_subtype hexact hf).symm
  let e₂ : G ≃+ Submodule.torsion ℤ G × (Fin r →₀ ℤ) :=
    e₁.toAddEquiv.trans ((AddEquiv.refl _).prodCongr g.toAddEquiv)
  let e₃ : G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G :=
    e₂.trans <| AddEquiv.prodComm.trans <|
      Finsupp.addEquivFunOnFinite.prodCongr moduleTorsionAddEquiv
  have hfinTor : Finite (AddCommGroup.torsion G) := finite_torsion_of_fg G
  have : Module.Finite ℤ (AddCommGroup.torsion G) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have htor_rk : Module.finrank ℤ (AddCommGroup.torsion G) = 0 :=
    Module.IsTorsion.finrank_eq_zero
      (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  have hr : Module.finrank ℤ G = r := by
    rw [e₃.toIntLinearEquiv.finrank_eq, finrank_prod_int, Module.finrank_fin_fun, htor_rk,
      add_zero]
  exact hr ▸ ⟨e₃⟩

end PrivateHelpers

section QuadraticCosetCount

/-- Any function `q : G → ℝ` scaling quadratically under natural multiples vanishes on every
finite-order element of `G`. -/
theorem quadratic_eq_zero_of_isOfFinAddOrder {G : Type*} [AddCommGroup G] {q : G → ℝ}
    (hnsmul : ∀ (m : ℕ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x) {t : G}
    (ht : IsOfFinAddOrder t) :
    q t = 0 := by
  have hq0 : q 0 = 0 := by
    have h0 := hnsmul 0 0
    simpa using h0
  have hord := hnsmul (addOrderOf t) t
  rw [addOrderOf_nsmul_eq_zero, hq0] at hord
  have hpos : (0 : ℝ) < (addOrderOf t : ℝ) := Nat.cast_pos.mpr ht.addOrderOf_pos
  exact (mul_eq_zero.mp hord.symm).resolve_left (pow_ne_zero 2 hpos.ne')

/-- Any quadratic function `q : G → ℝ` satisfying the parallelogram law and quadratic scaling
`q (m • x) = m² q(x)` is invariant under translation by torsion elements. -/
theorem quadratic_add_of_isOfFinAddOrder {G : Type*} [AddCommGroup G] {q : G → ℝ}
    (hpar : ∀ x y : G, q (x + y) + q (x - y) = 2 * (q x + q y))
    (hnsmul : ∀ (m : ℕ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x)
    (x : G) {t : G} (ht : IsOfFinAddOrder t) :
    q (x + t) = q x := by
  have hqt : q t = 0 := quadratic_eq_zero_of_isOfFinAddOrder hnsmul ht
  set a : ℝ := q (x + t) - q x
  have hlin : ∀ k : ℕ,
      q (x + k • t) = q x + (k : ℝ) * a ∧
        q (x + (k + 1) • t) = q x + ((k + 1 : ℕ) : ℝ) * a := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp
      · simp only [zero_add, one_nsmul, Nat.cast_one, one_mul, a]
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hstep := hpar (x + (k + 1) • t) t
      have hadd : x + (k + 1) • t + t = x + (k + 1 + 1) • t := by
        rw [add_assoc, ← succ_nsmul]
      have hsub : x + (k + 1) • t - t = x + k • t := by
        rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]
      rw [hadd, hsub, hqt, ih.1, ih.2] at hstep
      push_cast at hstep ⊢
      linarith
  have hord := (hlin (addOrderOf t)).1
  rw [addOrderOf_nsmul_eq_zero, add_zero] at hord
  have hpos : (0 : ℝ) < (addOrderOf t : ℝ) := Nat.cast_pos.mpr ht.addOrderOf_pos
  have ha0 : a = 0 := by nlinarith
  linarith [ha0]

/-- **Under standard Lean axioms, abstract Mordell–Weil lattice-coset counting theorem (`ℕ`
bound):** for a finitely
generated abelian group `G` and a nonnegative quadratic function `q : G → ℝ` bounded below by
`δ > 0` on non-torsion elements, the sublevel set `{P : G | q P ≤ T}` (`T ≥ 0`) is finite with
cardinality at most `Nat.card (AddCommGroup.torsion G) * (⌊2 * √(T / δ)⌋₊ + 1) ^ rank(G)`. -/
theorem finite_and_ncard_quadratic_le {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {q : G → ℝ} {δ T : ℝ}
    (hpar : ∀ x y : G, q (x + y) + q (x - y) = 2 * (q x + q y))
    (hnsmul : ∀ (m : ℕ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x)
    (hnonneg : ∀ x : G, 0 ≤ q x)
    (hδ : 0 < δ) (hT : 0 ≤ T)
    (hgap : ∀ x : G, ¬ IsOfFinAddOrder x → δ ≤ q x) :
    {P : G | q P ≤ T}.Finite ∧
      {P : G | q P ≤ T}.ncard ≤
        Nat.card (AddCommGroup.torsion G) *
          (⌊2 * Real.sqrt (T / δ)⌋₊ + 1) ^ Module.finrank ℤ G := by
  classical
  set r : ℕ := Module.finrank ℤ G
  set m : ℕ := ⌊2 * Real.sqrt (T / δ)⌋₊ + 1
  have hm_ne : NeZero m := ⟨Nat.succ_ne_zero _⟩
  have h4T_lt : 4 * T < (m : ℝ) ^ 2 * δ := by
    have hs_nonneg : 0 ≤ Real.sqrt (T / δ) := Real.sqrt_nonneg _
    have hm_gt : 2 * Real.sqrt (T / δ) < (m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 * Real.sqrt (T / δ))
      simpa [m, Nat.cast_add, Nat.cast_one] using hfl
    have hsq : (2 * Real.sqrt (T / δ)) ^ 2 < (m : ℝ) ^ 2 := by nlinarith
    have hdiv : (2 * Real.sqrt (T / δ)) ^ 2 = 4 * (T / δ) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hT hδ.le)]
      norm_num
    rw [hdiv] at hsq
    have hmul := mul_lt_mul_of_pos_right hsq hδ
    rwa [mul_assoc, div_mul_cancel₀ T hδ.ne'] at hmul
  obtain ⟨e⟩ := nonempty_addEquiv_fin_finrank_prod_torsion G
  have hfinTor : Finite (AddCommGroup.torsion G) := finite_torsion_of_fg G
  let π : G → (Fin r → ZMod m) := fun x i ↦ ((e x).1 i : ZMod m)
  set S : Set G := {P : G | q P ≤ T}
  have hfiber : ∀ {P Q : G}, P ∈ S → Q ∈ S → π P = π Q → P - Q ∈ AddCommGroup.torsion G := by
    intro P Q hP hQ hπ
    have hdvd : ∀ i : Fin r, (m : ℤ) ∣ (e (P - Q)).1 i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hi : ((e P).1 i : ZMod m) = ((e Q).1 i : ZMod m) := congrFun hπ i
      have hsub : (e (P - Q)).1 i = (e P).1 i - (e Q).1 i := by
        simp [map_sub]
      rw [hsub, Int.cast_sub, hi, sub_self]
    let c : Fin r → ℤ := fun i ↦ (hdvd i).choose
    have hc : ∀ i : Fin r, (e (P - Q)).1 i = (m : ℤ) * c i := fun i ↦ (hdvd i).choose_spec
    let R : G := e.symm (c, 0)
    let t₀ : G := e.symm (0, (e (P - Q)).2)
    have hdecomp : P - Q = m • R + t₀ := by
      apply e.injective
      rw [map_add, map_nsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      ext i
      · change (e (P - Q)).1 i = m • c i + 0
        rw [add_zero, nsmul_eq_mul, hc i]
      · simp
    have ht₀ : IsOfFinAddOrder t₀ := by
      have ht : IsOfFinAddOrder (e (P - Q)).2.1 := (e (P - Q)).2.2
      rw [isOfFinAddOrder_iff_nsmul_eq_zero] at ht ⊢
      obtain ⟨n, hn, hnt⟩ := ht
      refine ⟨n, hn, ?_⟩
      apply e.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
      ext
      · simp
      · simpa using hnt
    have hq_eq : q (P - Q) = (m : ℝ) ^ 2 * q R := by
      rw [hdecomp, quadratic_add_of_isOfFinAddOrder hpar hnsmul (m • R) ht₀, hnsmul]
    have hq_le : q (P - Q) ≤ 4 * T := by
      have hp := hpar P Q
      have hnn := hnonneg (P + Q)
      change q P ≤ T at hP
      change q Q ≤ T at hQ
      linarith
    have hR_fin : IsOfFinAddOrder R := by
      by_contra hR_inf
      have hR_gap : δ ≤ q R := hgap R hR_inf
      have hm2_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
      have hmul : (m : ℝ) ^ 2 * δ ≤ (m : ℝ) ^ 2 * q R :=
        mul_le_mul_of_nonneg_left hR_gap hm2_nonneg
      linarith
    rw [AddCommGroup.mem_torsion, hdecomp]
    exact (hR_fin.nsmul (n := m)).add ht₀
  let rep : (Fin r → ZMod m) → G := fun v ↦
    if h : ∃ P₀ ∈ S, π P₀ = v then h.choose else 0
  have hrep_spec : ∀ {P : G}, P ∈ S → rep (π P) ∈ S ∧ π (rep (π P)) = π P := by
    intro P hP
    have hex : ∃ P₀ ∈ S, π P₀ = π P := ⟨P, hP, rfl⟩
    simp only [rep, hex, ↓reduceDIte]
    exact hex.choose_spec
  let Φ : S → (Fin r → ZMod m) × AddCommGroup.torsion G := fun x ↦
    (π x.1, ⟨x.1 - rep (π x.1), hfiber x.2 (hrep_spec x.2).1 (hrep_spec x.2).2.symm⟩)
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hπ : π x.1 = π y.1 := congrArg Prod.fst hxy
    have hsub : x.1 - rep (π x.1) = y.1 - rep (π y.1) :=
      congrArg (fun p ↦ (p.2 : G)) hxy
    rw [hπ] at hsub
    exact Subtype.ext (sub_left_inj.mp hsub)
  have hfinS : Finite S := Finite.of_injective Φ hΦ_inj
  refine ⟨Set.toFinite S, ?_⟩
  rw [← Nat.card_coe_set_eq]
  have hle : Nat.card S ≤ Nat.card ((Fin r → ZMod m) × AddCommGroup.torsion G) :=
    Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin r),
    Fintype.card_fin, mul_comm] at hle
  exact hle

/-- **Under standard Lean axioms, abstract Mordell–Weil lattice-coset counting theorem (`ℝ`
bound):** under the same
hypotheses as `finite_and_ncard_quadratic_le`,
`({P : G | q P ≤ T}.ncard : ℝ) ≤ Nat.card (AddCommGroup.torsion G) * (1 + 2 * √(T / δ)) ^ rank(G)`.
-/
theorem finite_and_ncard_quadratic_le_real {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {q : G → ℝ} {δ T : ℝ}
    (hpar : ∀ x y : G, q (x + y) + q (x - y) = 2 * (q x + q y))
    (hnsmul : ∀ (m : ℕ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x)
    (hnonneg : ∀ x : G, 0 ≤ q x)
    (hδ : 0 < δ) (hT : 0 ≤ T)
    (hgap : ∀ x : G, ¬ IsOfFinAddOrder x → δ ≤ q x) :
    {P : G | q P ≤ T}.Finite ∧
      ({P : G | q P ≤ T}.ncard : ℝ) ≤
        (Nat.card (AddCommGroup.torsion G) : ℝ) *
          (1 + 2 * Real.sqrt (T / δ)) ^ Module.finrank ℤ G := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_quadratic_le hpar hnsmul hnonneg hδ hT hgap
  refine ⟨hfin, ?_⟩
  have hcast : ({P : G | q P ≤ T}.ncard : ℝ) ≤
      (Nat.card (AddCommGroup.torsion G) : ℝ) *
        ((⌊2 * Real.sqrt (T / δ)⌋₊ : ℝ) + 1) ^ Module.finrank ℤ G := by
    exact_mod_cast hcard
  have hfl : (⌊2 * Real.sqrt (T / δ)⌋₊ : ℝ) + 1 ≤ 1 + 2 * Real.sqrt (T / δ) := by
    have h0 : 0 ≤ 2 * Real.sqrt (T / δ) := by positivity
    linarith [Nat.floor_le h0]
  have hpow : ((⌊2 * Real.sqrt (T / δ)⌋₊ : ℝ) + 1) ^ Module.finrank ℤ G ≤
      (1 + 2 * Real.sqrt (T / δ)) ^ Module.finrank ℤ G :=
    pow_le_pow_left₀ (by positivity) hfl _
  exact hcast.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))

/-- If a finitely generated abelian group `G` has `ℤ`-rank `0`, then every subset of `G` is finite
with cardinality at most `Nat.card (AddCommGroup.torsion G)`. -/
theorem finite_and_ncard_le_torsion_of_finrank_eq_zero {G : Type*} [AddCommGroup G]
    [hFG : AddGroup.FG G] (hr : Module.finrank ℤ G = 0) (s : Set G) :
    s.Finite ∧ s.ncard ≤ Nat.card (AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hFG
  have htor : Module.IsTorsion ℤ G :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ) (M := G)).mp hr
  have hfinG : Finite G := Module.finite_of_fg_torsion G htor
  have hfinTor : Finite (AddCommGroup.torsion G) := finite_torsion_of_fg G
  have hmem : ∀ x : G, x ∈ AddCommGroup.torsion G := fun x ↦ by
    rw [AddCommGroup.mem_torsion]
    exact (isAddTorsion_iff_isTorsion_int.mpr htor) x
  let ι : s → AddCommGroup.torsion G := fun x ↦ ⟨x.1, hmem x.1⟩
  have hι : Function.Injective ι := fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : AddCommGroup.torsion G → G) hxy)
  refine ⟨Set.toFinite s, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective ι hι

end QuadraticCosetCount

section AbstractWitnessesAndSharpness

/-- Concrete active witness under standard Lean axioms on `ℤ` with `q(x) = x²` and `δ = 1`: for
every `T ≥ 0`,
`{x : ℤ | (x : ℝ) ^ 2 ≤ T}` is finite of cardinality at most `⌊2 * √T⌋₊ + 1`. -/
theorem finite_and_ncard_int_sq_le {T : ℝ} (hT : 0 ≤ T) :
    {x : ℤ | (x : ℝ) ^ 2 ≤ T}.Finite ∧
      {x : ℤ | (x : ℝ) ^ 2 ≤ T}.ncard ≤ ⌊2 * Real.sqrt T⌋₊ + 1 := by
  have hFG : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hres := finite_and_ncard_quadratic_le (G := ℤ) (q := fun x : ℤ ↦ (x : ℝ) ^ 2)
    (δ := 1) (T := T)
    (fun x y ↦ by push_cast; ring)
    (fun m x ↦ by simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; ring)
    (fun x ↦ sq_nonneg _)
    one_pos hT
    (fun x hx ↦ by
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hx IsOfFinAddOrder.zero
      have h1 : (1 : ℤ) ≤ x ^ 2 := by
        rcases lt_or_gt_of_ne hx0 with h | h <;> nlinarith
      exact_mod_cast h1)
  have htor : Subsingleton (AddCommGroup.torsion ℤ) := ⟨fun a b ↦ by
    apply Subtype.ext
    have ha : a.1 = 0 := by
      obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp a.2
      simp only [nsmul_eq_mul] at hna
      exact (mul_eq_zero.mp hna).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    have hb : b.1 = 0 := by
      obtain ⟨n, hn, hnb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp b.2
      simp only [nsmul_eq_mul] at hnb
      exact (mul_eq_zero.mp hnb).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    rw [ha, hb]⟩
  have hcard : Nat.card (AddCommGroup.torsion ℤ) = 1 := Nat.card_unique
  simpa [hcard, Module.finrank_self, div_one] using hres

/-- **Sharpness counterexample (dropping `0 < δ`, under standard Lean axioms):** on `ℤ`, the
identically zero
function satisfies the parallelogram law, quadratic scaling, nonnegativity, and the gap inequality
at `δ = 0`, yet its sublevel set `{x : ℤ | q x ≤ T}` is infinite for every `T ≥ 0`. -/
theorem infinite_int_const_zero_le {T : ℝ} (hT : 0 ≤ T) :
    let q : ℤ → ℝ := fun _ ↦ 0
    (∀ x y : ℤ, q (x + y) + q (x - y) = 2 * (q x + q y)) ∧
      (∀ (m : ℕ) (x : ℤ), q (m • x) = (m : ℝ) ^ 2 * q x) ∧
      (∀ x : ℤ, 0 ≤ q x) ∧
      (∀ x : ℤ, ¬ IsOfFinAddOrder x → (0 : ℝ) ≤ q x) ∧
      Set.Infinite {x : ℤ | q x ≤ T} := by
  refine ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, ?_⟩
  have huniv : {x : ℤ | (fun _ : ℤ ↦ (0 : ℝ)) x ≤ T} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ hT
  rw [huniv]
  exact Set.infinite_univ

/-- **Sharpness counterexample (dropping `AddGroup.FG`, under standard Lean axioms):** on `ℕ →₀
ℤ`, the sum of
squares `q(f) = ∑ i, (f i)²` satisfies the parallelogram law, quadratic scaling, nonnegativity, and
the uniform lower bound `1 ≤ q(f)` for every non-torsion `f`, yet `{f : ℕ →₀ ℤ | q(f) ≤ 1}` is
infinite. -/
theorem infinite_finsupp_sum_sq_le_one :
    (∀ f g : ℕ →₀ ℤ,
      (f + g).sum (fun _ a ↦ (a : ℝ) ^ 2) + (f - g).sum (fun _ a ↦ (a : ℝ) ^ 2) =
        2 * (f.sum (fun _ a ↦ (a : ℝ) ^ 2) + g.sum (fun _ a ↦ (a : ℝ) ^ 2))) ∧
    (∀ (m : ℕ) (f : ℕ →₀ ℤ),
      (m • f).sum (fun _ a ↦ (a : ℝ) ^ 2) = (m : ℝ) ^ 2 * f.sum (fun _ a ↦ (a : ℝ) ^ 2)) ∧
    (∀ f : ℕ →₀ ℤ, 0 ≤ f.sum (fun _ a ↦ (a : ℝ) ^ 2)) ∧
    (∀ f : ℕ →₀ ℤ, ¬ IsOfFinAddOrder f → 1 ≤ f.sum (fun _ a ↦ (a : ℝ) ^ 2)) ∧
    Set.Infinite {f : ℕ →₀ ℤ | f.sum (fun _ a ↦ (a : ℝ) ^ 2) ≤ 1} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    let s : Finset ℕ := f.support ∪ g.support
    have hfg : ∀ h : ℕ →₀ ℤ, h.support ⊆ s →
        h.sum (fun _ a ↦ (a : ℝ) ^ 2) = ∑ i ∈ s, (h i : ℝ) ^ 2 := fun h hs ↦ by
      rw [Finsupp.sum]
      exact Finset.sum_subset hs fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]
    have hadd : (f + g).support ⊆ s := Finsupp.support_add
    have hsub : (f - g).support ⊆ s := by
      intro i hi
      simp only [Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply, ne_eq] at hi
      by_contra hns
      simp only [s, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_ne_iff] at hns
      exact hi (by simp [hns.1, hns.2])
    rw [hfg (f + g) hadd, hfg (f - g) hsub, hfg f Finset.subset_union_left,
      hfg g Finset.subset_union_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Int.cast_add,
      Int.cast_sub]
    ring
  · intro m f
    have hsupp : (m • f).support ⊆ f.support := Finsupp.support_smul
    rw [Finsupp.sum, Finset.sum_subset hsupp (fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]), Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  · intro f
    exact Finsupp.sum_nonneg fun _ _ ↦ sq_nonneg _
  · intro f hf
    have hf0 : f ≠ 0 := fun h0 ↦ hf (h0 ▸ IsOfFinAddOrder.zero)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hf0
    have hfi : f i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have h1 : (1 : ℝ) ≤ (f i : ℝ) ^ 2 := by
      have hz : (1 : ℤ) ≤ (f i) ^ 2 := by
        rcases lt_or_gt_of_ne hfi with h | h <;> nlinarith
      exact_mod_cast hz
    rw [Finsupp.sum]
    exact h1.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j : ℝ)) hi)
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ Finsupp.single n (1 : ℤ)) ?_ ?_
    · intro a b hab
      have hval := congrFun (congrArg DFunLike.coe hab) a
      simp only [Finsupp.single_eq_same] at hval
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at hval
      omega
    · intro n
      simp only [Set.mem_ofPred_eq]
      rw [Finsupp.sum_single_index (by norm_num)]
      norm_num

end AbstractWitnessesAndSharpness

end AddCommGroup

/-! ### standard Lean axioms Elliptic Curve Canonical-Height and Naïve-Height Counting -/

namespace WeierstrassCurve

section PureEllipticCounting

/-- **Under standard Lean axioms, canonical-height counting theorem (`ℕ` bound):** for an elliptic
curve `W` over a
number field `K` with a positive canonical-height lower bound `δ > 0` on non-torsion points,
`{P : W.toAffine.Point | P.canonicalHeight ≤ T}` (`T ≥ 0`) is finite with cardinality at most
`Nat.card (AddCommGroup.torsion W.toAffine.Point) * (⌊2 * √(T / δ)⌋₊ + 1) ^ rank(W(K))`. -/
theorem finite_and_ncard_canonicalHeight_le_nat {K : Type*} [Field K] [DecidableEq K]
    [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] {δ T : ℝ} (hδ : 0 < δ)
    (hT : 0 ≤ T)
    (hgap : ∀ P : W.toAffine.Point, ¬ IsOfFinAddOrder P → δ ≤ P.canonicalHeight) :
    {P : W.toAffine.Point | P.canonicalHeight ≤ T}.Finite ∧
      {P : W.toAffine.Point | P.canonicalHeight ≤ T}.ncard ≤
        Nat.card (AddCommGroup.torsion W.toAffine.Point) *
          (⌊2 * Real.sqrt (T / δ)⌋₊ + 1) ^ Module.finrank ℤ W.toAffine.Point := by
  have : AddGroup.FG W.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  exact AddCommGroup.finite_and_ncard_quadratic_le
    Affine.Point.canonicalHeight_parallelogram_law
    Affine.Point.canonicalHeight_nsmul
    Affine.Point.canonicalHeight_nonneg
    hδ hT hgap

/-- **Under standard Lean axioms, canonical-height counting theorem (`ℝ` bound):** for an elliptic
curve `W` over a
number field `K` with a positive canonical-height lower bound `δ > 0` on non-torsion points,
`{P : W.toAffine.Point | P.canonicalHeight ≤ T}` (`T ≥ 0`) is finite with
`ncard ≤ Nat.card (AddCommGroup.torsion W.toAffine.Point) * (1 + 2 * √(T / δ)) ^ rank(W(K))`. -/
theorem finite_and_ncard_canonicalHeight_le {K : Type*} [Field K] [DecidableEq K]
    [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] {δ T : ℝ} (hδ : 0 < δ)
    (hT : 0 ≤ T)
    (hgap : ∀ P : W.toAffine.Point, ¬ IsOfFinAddOrder P → δ ≤ P.canonicalHeight) :
    {P : W.toAffine.Point | P.canonicalHeight ≤ T}.Finite ∧
      ({P : W.toAffine.Point | P.canonicalHeight ≤ T}.ncard : ℝ) ≤
        (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) *
          (1 + 2 * Real.sqrt (T / δ)) ^ Module.finrank ℤ W.toAffine.Point := by
  have : AddGroup.FG W.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  exact AddCommGroup.finite_and_ncard_quadratic_le_real
    Affine.Point.canonicalHeight_parallelogram_law
    Affine.Point.canonicalHeight_nsmul
    Affine.Point.canonicalHeight_nonneg
    hδ hT hgap

/-- **Under standard Lean axioms, naïve-height counting theorem (explicit height-difference
bound):** given `D` with
`|P.canonicalHeight - P.naiveHeight| ≤ D` for all `P ∈ W(K)`, any canonical-height gap `δ > 0`
yields a finite sublevel set `{P | P.naiveHeight ≤ H}` (`H ≥ 0`) of cardinality at most
`Nat.card (AddCommGroup.torsion W.toAffine.Point) * (1 + 2 * √((H + D) / δ)) ^ rank(W(K))`. -/
theorem finite_and_ncard_naiveHeight_le_of_abs_sub_le {K : Type*} [Field K] [DecidableEq K]
    [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] {D δ H : ℝ}
    (hD : ∀ P : W.toAffine.Point, |P.canonicalHeight - P.naiveHeight| ≤ D)
    (hδ : 0 < δ) (hH : 0 ≤ H)
    (hgap : ∀ P : W.toAffine.Point, ¬ IsOfFinAddOrder P → δ ≤ P.canonicalHeight) :
    {P : W.toAffine.Point | P.naiveHeight ≤ H}.Finite ∧
      ({P : W.toAffine.Point | P.naiveHeight ≤ H}.ncard : ℝ) ≤
        (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) *
          (1 + 2 * Real.sqrt ((H + D) / δ)) ^ Module.finrank ℤ W.toAffine.Point := by
  have hD_nonneg : 0 ≤ D := le_trans (abs_nonneg _) (hD 0)
  have hsub : {P : W.toAffine.Point | P.naiveHeight ≤ H} ⊆
      {P : W.toAffine.Point | P.canonicalHeight ≤ H + D} := by
    intro P hP
    have hle := (abs_le.mp (hD P)).2
    change P.naiveHeight ≤ H at hP
    change P.canonicalHeight ≤ H + D
    linarith
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_canonicalHeight_le W hδ (add_nonneg hH hD_nonneg) hgap
  refine ⟨hfin.subset hsub, ?_⟩
  have hle_nat : ({P : W.toAffine.Point | P.naiveHeight ≤ H}.ncard : ℝ) ≤
      ({P : W.toAffine.Point | P.canonicalHeight ≤ H + D}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact hle_nat.trans hcard

/-- **Under standard Lean axioms, naïve-height counting theorem:** for every elliptic curve `W`
over a number field
`K`, there exists a curve-dependent constant `D ≥ 0` such that for every `δ > 0`, `H ≥ 0`, and
non-torsion canonical-height lower bound `δ`, `{P : W.toAffine.Point | P.naiveHeight ≤ H}` is
finite with cardinality at most
`Nat.card (AddCommGroup.torsion W.toAffine.Point) * (1 + 2 * √((H + D) / δ)) ^ rank(W(K))`. -/
theorem finite_and_ncard_naiveHeight_le {K : Type*} [Field K] [DecidableEq K]
    [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {δ H : ℝ}, 0 < δ → 0 ≤ H →
        (∀ P : W.toAffine.Point, ¬ IsOfFinAddOrder P → δ ≤ P.canonicalHeight) →
          {P : W.toAffine.Point | P.naiveHeight ≤ H}.Finite ∧
            ({P : W.toAffine.Point | P.naiveHeight ≤ H}.ncard : ℝ) ≤
              (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) *
                (1 + 2 * Real.sqrt ((H + D) / δ)) ^ Module.finrank ℤ W.toAffine.Point := by
  obtain ⟨D, hD⟩ := Affine.Point.abs_canonicalHeight_sub_naiveHeight_le (W := W.toAffine)
  exact ⟨D, le_trans (abs_nonneg _) (hD 0),
    fun hδ hH hgap ↦ finite_and_ncard_naiveHeight_le_of_abs_sub_le W hD hδ hH hgap⟩

/-- **Under standard Lean axioms, rank-zero counting bound (no height gap required):** when
`Module.finrank ℤ W.toAffine.Point = 0`, every canonical-height sublevel set has cardinality at
most `Nat.card (AddCommGroup.torsion W.toAffine.Point)`. -/
theorem ncard_canonicalHeight_le_of_rank_zero {K : Type*} [Field K] [DecidableEq K]
    [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hr : Module.finrank ℤ W.toAffine.Point = 0) (T : ℝ) :
    {P : W.toAffine.Point | P.canonicalHeight ≤ T}.ncard ≤
      Nat.card (AddCommGroup.torsion W.toAffine.Point) := by
  have : AddGroup.FG W.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  exact (AddCommGroup.finite_and_ncard_le_torsion_of_finrank_eq_zero hr
    {P : W.toAffine.Point | P.canonicalHeight ≤ T}).2

/-- Under standard Lean axioms, concrete elliptic-curve base-case witness on `y² = x³ - x` over
`ℚ`: at `T = 0`,
the torsion points `0` and `(0, 0)` both lie in `{P | P.canonicalHeight ≤ 0}`, so this sublevel
set has cardinality at least `2`. -/
theorem curveX3SubX_zero_and_pointZero_mem_canonicalHeight_le_zero :
    (0 : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point) ∈
        {P : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point | P.canonicalHeight ≤ 0} ∧
      TauCeti.CurveX3SubX.pointZero ℚ ∈
        {P : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point | P.canonicalHeight ≤ 0} ∧
      2 ≤ {P : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point | P.canonicalHeight ≤ 0}.ncard := by
  set S : Set (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point :=
    {P | P.canonicalHeight ≤ 0}
  have h0 : (0 : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point) ∈ S := by
    simp [S]
  have hP0 : TauCeti.CurveX3SubX.pointZero ℚ ∈ S := by
    change (TauCeti.CurveX3SubX.pointZero ℚ).canonicalHeight ≤ 0
    rw [Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder
      (PaperLib.WeierstrassCurve.isOfFinAddOrder_curveX3SubX_pointZero ℚ)]
  have hfin : S.Finite :=
    Northcott.finite_le
      (h := Affine.Point.canonicalHeight (W := (TauCeti.CurveX3SubX.curve ℚ).toAffine)) 0
  have hsub : ({0, TauCeti.CurveX3SubX.pointZero ℚ} :
      Set (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point) ⊆ S := by
    rintro P (rfl | rfl)
    · exact h0
    · exact hP0
  have hpair : ({0, TauCeti.CurveX3SubX.pointZero ℚ} :
      Set (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point).ncard = 2 :=
    Set.ncard_pair TauCeti.CurveX3SubX.pointZero_ne_zero.symm
  refine ⟨h0, hP0, ?_⟩
  rw [← hpair]
  exact Set.ncard_le_ncard hsub hfin

end PureEllipticCounting

end WeierstrassCurve
