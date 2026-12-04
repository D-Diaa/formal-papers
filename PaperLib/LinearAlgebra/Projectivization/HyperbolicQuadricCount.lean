module

public import PaperLib.LinearAlgebra.Projectivization.HyperbolicQuadricOvoid

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant
import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness

/-!
# Cardinality Formulas on Finite Projective Hyperbolic, Parabolic, and Elliptic Quadrics

This module establishes characteristic-free finite-field point, cone, orthogonal-section,
generator, and ovoid counting formulas for projective quadrics over arbitrary finite fields `F`
of cardinality `q := Nat.card F` (including `q = 2` and characteristic `2`):

1. **Quadric point counts via orthogonal hyperbolic-plane splitting**:
   `Projectivization.ncard_projectiveQuadric_hyperbolicPlaneForm_prod` (`|W| + q * |𝒬(Q₀)| + 1`),
   yielding closed forms for arbitrary `hyperbolicSpace F m ⊕ Q₀`, hyperbolic quadrics
   `Q^+(2m - 1, q)` (`ncard_projectiveQuadric_hyperbolicSpace`,
   `ncard_projectiveQuadric_hyperbolicSpace_div`, `ncard_projectiveQuadric_of_isNeutral`),
   parabolic quadrics `Q(2m, q)` (`ncard_projectiveQuadric_parabolic`), and elliptic quadrics
   `Q^-(2m + 1, q)` (`ncard_projectiveQuadric_elliptic`).
2. **Cones and polar-orthogonal sections**:
   `Projectivization.ncard_cone_inter_projectiveQuadric`,
   `Projectivization.ncard_polarOrthogonal_inter_projectiveQuadric_of_isTotallyIsotropic`,
   `ncard_polarOrthogonal_inter_projectiveQuadric_point`,
   `ncard_polarOrthogonal_inter_projectiveQuadric_line`,
   `ncard_polarOrthogonal_inter_projectiveQuadric_of_isNeutral`, and
   `ncard_polarOrthogonal_inter_projectiveQuadric_secant`.
3. **Subspace-quadric intersections, generator counts, and ovoid cardinality**:
   `Projectivization.nonempty_inter_projectiveQuadric_of_three_le_finrank`,
   `Projectivization.ncard_isQuadricGenerator_of_isNeutral`,
   `Projectivization.ncard_isQuadricGenerator_hyperbolicSpace`,
   `Projectivization.ncard_isQuadricGenerator_containing_point`,
   `Projectivization.IsQuadricOvoid.ncard_eq`, and
   `Projectivization.IsPartialOvoid.isQuadricOvoid_of_ncard_eq`.
4. **Concrete `ZMod 2` witnesses**: `135` points and `270` generators on `Q^+(7, 2)`.
-/

public section

open scoped LinearAlgebra.Projectivization
open QuadraticMap

namespace Projectivization

private lemma natCard_units_eq (F : Type*) [Field F] [Finite F] :
    Nat.card Fˣ = Nat.card F - 1 := by
  classical
  let e : Fˣ ⊕ Unit ≃ F :=
    { toFun := Sum.elim Units.val (fun _ ↦ 0)
      invFun := fun x ↦ if hx : x = 0 then .inr () else .inl (Units.mk0 x hx)
      left_inv := fun x ↦ by rcases x with u | ⟨⟩ <;> simp [Units.ne_zero]
      right_inv := fun x ↦ by by_cases hx : x = 0 <;> simp [hx] }
  have h := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at h
  omega

private lemma geom_sum_mul_sub_one (q m : ℕ) :
    (∑ i ∈ Finset.range m, q ^ i) * (q - 1) = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
      have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq1
      have hle : q ^ m ≤ q ^ m * q := Nat.le_mul_of_pos_right _ hq1
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ, Nat.mul_sub_left_distrib, mul_one]
      omega

private lemma natCard_fin_geom_sum {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] :
    Nat.card (ℙ F V) = ∑ i ∈ Finset.range (Module.finrank F V), Nat.card F ^ i := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  have h := sub_one_mul_card_eq_pow_finrank_sub_one (F := F) (V := V)
  rw [← geom_sum_mul_sub_one (Nat.card F) (Module.finrank F V), mul_comm] at h
  exact mul_right_cancel₀ (by omega : Nat.card F - 1 ≠ 0) h

private lemma natCard_ne_zero_apply_eq_zero {F U : Type*} [Field F] [Finite F] [AddCommGroup U]
    [Module F U] (Q : QuadraticForm F U) :
    Nat.card {v : U // v ≠ 0 ∧ Q v = 0} = (Nat.card F - 1) * (projectiveQuadric Q).ncard := by
  let S := {v : U // v ≠ 0 ∧ Q v = 0}
  let P := (projectiveQuadric Q) × Fˣ
  let φ : P → S := fun ⟨p, c⟩ ↦
    ⟨(c : F) • p.1.rep, smul_ne_zero c.ne_zero p.1.rep_ne_zero, by
      rw [Q.map_smul, mem_projectiveQuadric_iff_rep.mp p.2, smul_zero]⟩
  have hφ_inj : Function.Injective φ := fun ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ h ↦ by
    have hvec : (c₁ : F) • p₁.1.rep = (c₂ : F) • p₂.1.rep := congrArg Subtype.val h
    have hp : p₁.1 = p₂.1 := by
      rw [← p₁.1.mk_rep, ← p₂.1.mk_rep, mk_eq_mk_iff']
      refine ⟨(c₂ : F) / (c₁ : F), ?_⟩
      rw [div_eq_mul_inv, mul_comm (c₂ : F), mul_smul, ← hvec, ← mul_smul,
        inv_mul_cancel₀ c₁.ne_zero, one_smul]
    have hp' : p₁ = p₂ := Subtype.ext hp
    subst hp'
    have hc : (c₁ : F) = (c₂ : F) :=
      smul_left_injective F p₁.1.rep_ne_zero (congrArg Subtype.val h)
    exact Prod.ext rfl (Units.ext hc)
  have hφ_surj : Function.Surjective φ := fun ⟨v, hv0, hvQ⟩ ↦ by
    let p : projectiveQuadric Q := ⟨mk F v hv0, (mk_mem_projectiveQuadric_iff hv0).mpr hvQ⟩
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F v p.1.rep hv0 p.1.rep_ne_zero).mp p.1.mk_rep.symm
    refine ⟨⟨p, c⟩, Subtype.ext ?_⟩
    simpa [φ, Units.smul_def] using hc
  have heq := Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  rw [Nat.card_prod, natCard_units_eq F, Nat.card_coe_set_eq, mul_comm] at heq
  exact heq.symm

/-! ### 1. Point counting on finite projective quadrics -/

section QuadricPointCount

/-- Unit-multiplier similitudes preserve the cardinality of `projectiveQuadric`. -/
theorem ncard_projectiveQuadric_of_isSimilitudeWith {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (e : V ≃ₗ[K] W) {u : Kˣ} (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap) :
    (projectiveQuadric Q₁).ncard = (projectiveQuadric Q₂).ncard := by
  have himg : mapEquiv e '' projectiveQuadric Q₁ = projectiveQuadric Q₂ := by
    ext q
    refine ⟨?_, fun hq ↦ ⟨(mapEquiv e).symm q, ?_, (mapEquiv e).apply_symm_apply q⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact (mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he p).mpr hp
    · rw [← mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he,
        (mapEquiv e).apply_symm_apply]
      exact hq
  rw [← himg, Set.ncard_image_of_injective _ (mapEquiv e).injective]

/-- Isometric equivalences preserve the cardinality of `projectiveQuadric`. -/
theorem ncard_projectiveQuadric_isometryEquiv {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (e : Q₁.IsometryEquiv Q₂) :
    (projectiveQuadric Q₁).ncard = (projectiveQuadric Q₂).ncard :=
  ncard_projectiveQuadric_of_isSimilitudeWith e.toLinearEquiv (u := (1 : Kˣ))
    (fun x ↦ by simp [e.map_app])

/-- Recursive orthogonal hyperbolic-plane point-counting formula over any finite field `F`:
`|𝒬(Q_hyp,1 ⊕ Q₀)| = |W| + |F| * |𝒬(Q₀)| + 1`. -/
theorem ncard_projectiveQuadric_hyperbolicPlaneForm_prod {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] [Finite W] (Q₀ : QuadraticForm F W) :
    (projectiveQuadric ((QuadraticForm.hyperbolicPlaneForm F).prod Q₀)).ncard =
      Nat.card W + Nat.card F * (projectiveQuadric Q₀).ncard + 1 := by
  classical
  let Q : QuadraticForm F ((F × F) × W) := (QuadraticForm.hyperbolicPlaneForm F).prod Q₀
  have hQ_apply (a b : F) (w : W) : Q ((a, b), w) = a * b + Q₀ w := by
    dsimp only [Q]
    rw [QuadraticMap.prod_apply, QuadraticForm.hyperbolicPlaneForm_apply]
  let fA : W → ℙ F ((F × F) × W) := fun w ↦
    mk F ((1, -Q₀ w), w) (fun h ↦ one_ne_zero (congrArg Prod.fst (congrArg Prod.fst h)))
  let A : Set (ℙ F ((F × F) × W)) := Set.range fA
  have hfA_inj : Function.Injective fA := fun w₁ w₂ h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have hc1 : (c : F) = 1 := by
      have h1 := congrArg Prod.fst (congrArg Prod.fst hc)
      simp only [Units.smul_def] at h1
      change (c : F) * 1 = 1 at h1
      rw [mul_one] at h1
      exact h1
    have h2 := congrArg Prod.snd hc
    simp only [Units.smul_def, hc1, one_smul] at h2
    exact h2.symm
  let B₀ := {w : W // Q₀ w = 0}
  let fB : B₀ → ℙ F ((F × F) × W) := fun w ↦
    mk F ((0, 1), w.1) (fun h ↦ one_ne_zero (congrArg Prod.snd (congrArg Prod.fst h)))
  let B : Set (ℙ F ((F × F) × W)) := Set.range fB
  have hfB_inj : Function.Injective fB := fun w₁ w₂ h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have hc1 : (c : F) = 1 := by
      have h1 := congrArg Prod.snd (congrArg Prod.fst hc)
      simp only [Units.smul_def] at h1
      change (c : F) * 1 = 1 at h1
      rw [mul_one] at h1
      exact h1
    have h2 := congrArg Prod.snd hc
    simp only [Units.smul_def, hc1, one_smul] at h2
    exact Subtype.ext h2.symm
  let inrMap : W →ₗ[F] ((F × F) × W) := LinearMap.inr F (F × F) W
  let fC : projectiveQuadric Q₀ → ℙ F ((F × F) × W) := fun q ↦
    Projectivization.map inrMap LinearMap.inr_injective q.1
  let C : Set (ℙ F ((F × F) × W)) := Set.range fC
  have hfC_inj : Function.Injective fC :=
    (Projectivization.map_injective inrMap LinearMap.inr_injective).comp Subtype.coe_injective
  have hQ_eq : projectiveQuadric Q = A ∪ B ∪ C := by
    ext p
    constructor
    · intro hp
      have hpQ : p.rep.1.1 * p.rep.1.2 + Q₀ p.rep.2 = 0 := by
        simpa only [← hQ_apply p.rep.1.1 p.rep.1.2 p.rep.2] using
          mem_projectiveQuadric_iff_rep.mp hp
      by_cases ha : p.rep.1.1 = 0
      · rw [ha, zero_mul, zero_add] at hpQ
        by_cases hb : p.rep.1.2 = 0
        · have hw0 : p.rep.2 ≠ 0 := fun hw ↦ p.rep_ne_zero (Prod.ext (Prod.ext ha hb) hw)
          refine Or.inr ⟨⟨mk F p.rep.2 hw0, (mk_mem_projectiveQuadric_iff hw0).mpr hpQ⟩, ?_⟩
          conv_rhs => rw [← p.mk_rep]
          exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by
            simp only [one_smul]; exact Prod.ext (Prod.ext ha hb) rfl⟩
        · refine Or.inl (Or.inr ⟨⟨(p.rep.1.2)⁻¹ • p.rep.2, ?_⟩, ?_⟩)
          · rw [Q₀.map_smul, hpQ, smul_zero]
          · conv_rhs => rw [← p.mk_rep]
            rw [mk_eq_mk_iff']
            refine ⟨(p.rep.1.2)⁻¹, ?_⟩
            apply Prod.ext
            · apply Prod.ext
              · change (p.rep.1.2)⁻¹ * p.rep.1.1 = 0
                rw [ha, mul_zero]
              · change (p.rep.1.2)⁻¹ * p.rep.1.2 = 1
                exact inv_mul_cancel₀ hb
            · rfl
      · refine Or.inl (Or.inl ⟨(p.rep.1.1)⁻¹ • p.rep.2, ?_⟩)
        conv_rhs => rw [← p.mk_rep]
        rw [mk_eq_mk_iff']
        refine ⟨(p.rep.1.1)⁻¹, ?_⟩
        apply Prod.ext
        · apply Prod.ext
          · change (p.rep.1.1)⁻¹ * p.rep.1.1 = 1
            exact inv_mul_cancel₀ ha
          · have hneg : -(Q₀ ((p.rep.1.1)⁻¹ • p.rep.2)) = (p.rep.1.1)⁻¹ * p.rep.1.2 := by
              rw [Q₀.map_smul, smul_eq_mul, show Q₀ p.rep.2 = -(p.rep.1.1 * p.rep.1.2) by
                linear_combination hpQ]
              field_simp [ha]
            change (p.rep.1.1)⁻¹ * p.rep.1.2 = -(Q₀ ((p.rep.1.1)⁻¹ • p.rep.2))
            exact hneg.symm
        · rfl
    · rintro ((⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨q, rfl⟩)
      · rw [mk_mem_projectiveQuadric_iff, hQ_apply]; simp
      · rw [mk_mem_projectiveQuadric_iff, hQ_apply, w.2]; simp
      · induction q using Subtype.rec with | mk q₀ hq₀ =>
        induction q₀ using ind with | h w hw =>
        change Projectivization.map inrMap LinearMap.inr_injective (mk F w hw) ∈ projectiveQuadric Q
        rw [Projectivization.map_mk, mk_mem_projectiveQuadric_iff]
        have hq0w : Q₀ w = 0 := (mk_mem_projectiveQuadric_iff hw).mp hq₀
        dsimp only [inrMap]
        rw [LinearMap.inr_apply, show (0 : F × F) = (0, 0) from rfl, hQ_apply 0 0 w,
          zero_mul, zero_add, hq0w]
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp (hw₁.trans hw₂.symm)
    have h0 := congrArg Prod.fst (congrArg Prod.fst hc)
    simp only [Units.smul_def] at h0
    change (c : F) * 0 = 1 at h0
    rw [mul_zero] at h0
    exact one_ne_zero h0.symm
  have hAC : Disjoint A C := Set.disjoint_left.mpr fun _ ⟨w₁, hw₁⟩ ⟨q, hq⟩ ↦ by
    induction q using Subtype.rec with | mk q₀ _ =>
    induction q₀ using ind with | h w₂ hw₂ =>
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp (hw₁.trans hq.symm)
    have h0 := congrArg Prod.fst (congrArg Prod.fst hc)
    simp only [Units.smul_def] at h0
    change (c : F) * 0 = 1 at h0
    rw [mul_zero] at h0
    exact one_ne_zero h0.symm
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun _ ⟨w₁, hw₁⟩ ⟨q, hq⟩ ↦ by
    induction q using Subtype.rec with | mk q₀ _ =>
    induction q₀ using ind with | h w₂ hw₂ =>
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp (hw₁.trans hq.symm)
    have h0 := congrArg Prod.snd (congrArg Prod.fst hc)
    simp only [Units.smul_def] at h0
    change (c : F) * 0 = 1 at h0
    rw [mul_zero] at h0
    exact one_ne_zero h0.symm
  have hA_card : A.ncard = Nat.card W := by
    rw [Set.ncard_range_of_injective hfA_inj]
  have hB₀_card : Nat.card B₀ = 1 + (Nat.card F - 1) * (projectiveQuadric Q₀).ncard := by
    let e : B₀ ≃ Unit ⊕ {w : W // w ≠ 0 ∧ Q₀ w = 0} :=
      { toFun := fun w ↦ if hw : w.1 = 0 then .inl () else .inr ⟨w.1, hw, w.2⟩
        invFun := Sum.elim (fun _ ↦ ⟨0, map_zero Q₀⟩) (fun w ↦ ⟨w.1, w.2.2⟩)
        left_inv := fun w ↦ by
          by_cases hw : w.1 = 0
          · dsimp only
            rw [dite_eq_left hw]
            exact Subtype.ext hw.symm
          · simp [hw]
        right_inv := fun x ↦ by
          rcases x with ⟨⟩ | ⟨w, hw0, hwQ⟩
          · simp
          · simp [hw0] }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique (α := Unit),
      natCard_ne_zero_apply_eq_zero Q₀]
  have hB_card : B.ncard = 1 + (Nat.card F - 1) * (projectiveQuadric Q₀).ncard := by
    rw [Set.ncard_range_of_injective hfB_inj, hB₀_card]
  have hC_card : C.ncard = (projectiveQuadric Q₀).ncard := by
    rw [Set.ncard_range_of_injective hfC_inj, Nat.card_coe_set_eq]
  have hAB_card : (A ∪ B).ncard = A.ncard + B.ncard :=
    Set.ncard_union_eq hAB (Set.toFinite A) (Set.toFinite B)
  have hABC_card : (A ∪ B ∪ C).ncard = (A ∪ B).ncard + C.ncard :=
    Set.ncard_union_eq (Disjoint.union_left hAC hBC) (Set.toFinite _) (Set.toFinite C)
  have hq1 : 1 ≤ Nat.card F := Nat.one_le_of_lt (Finite.one_lt_card (α := F))
  rw [hQ_eq, hABC_card, hAB_card, hA_card, hB_card, hC_card]
  have hmul : (Nat.card F - 1) * (projectiveQuadric Q₀).ncard + (projectiveQuadric Q₀).ncard =
      Nat.card F * (projectiveQuadric Q₀).ncard := by
    calc (Nat.card F - 1) * (projectiveQuadric Q₀).ncard + (projectiveQuadric Q₀).ncard
        = (Nat.card F - 1 + 1) * (projectiveQuadric Q₀).ncard := by ring
      _ = Nat.card F * (projectiveQuadric Q₀).ncard := by rw [Nat.sub_add_cancel hq1]
  omega

/-- Master inductive point count for `projectiveQuadric ((hyperbolicSpace F m).prod Q₀)` over
any finite field `F` and finite-dimensional space `W`. -/
theorem ncard_projectiveQuadric_hyperbolicSpace_prod {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (Q₀ : QuadraticForm F W) (m : ℕ) :
    (projectiveQuadric ((QuadraticForm.hyperbolicSpace F m).prod Q₀)).ncard =
      Nat.card F ^ m * (projectiveQuadric Q₀).ncard +
        (Nat.card F ^ (Module.finrank F W + m - 1) + 1) *
          ∑ i ∈ Finset.range m, Nat.card F ^ i := by
  have : Finite W := Module.finite_of_finite F
  induction m with
  | zero =>
    let e : ((QuadraticForm.hyperbolicSpace F 0).prod Q₀).IsometryEquiv Q₀ :=
      QuadraticMap.IsometryEquiv.prodSubsingletonLeft _ Q₀
    rw [ncard_projectiveQuadric_isometryEquiv e]
    simp
  | succ m ih =>
    let eCast : (QuadraticForm.hyperbolicSpace F (1 + m)).IsometryEquiv
        (QuadraticForm.hyperbolicSpace F (m + 1)) :=
      { toFun := fun x ↦
          (x.1 ∘ (finCongr (Nat.add_comm 1 m)).symm, x.2 ∘ (finCongr (Nat.add_comm 1 m)).symm)
        invFun := fun y ↦ (y.1 ∘ finCongr (Nat.add_comm 1 m), y.2 ∘ finCongr (Nat.add_comm 1 m))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
        map_app' := fun x ↦ by
          simp only [QuadraticForm.hyperbolicSpace_apply, Function.comp_apply]
          exact Equiv.sum_comp (finCongr (Nat.add_comm 1 m)).symm
            (fun i ↦ x.1 i * x.2 i) }
    let eLeft : ((QuadraticForm.hyperbolicPlaneForm F).prod
        (QuadraticForm.hyperbolicSpace F m)).IsometryEquiv
        (QuadraticForm.hyperbolicSpace F (m + 1)) :=
      (((QuadraticForm.hyperbolicSpace_one_equiv_hyperbolicPlaneForm F).symm.prod
        (QuadraticMap.IsometryEquiv.refl (QuadraticForm.hyperbolicSpace F m))).trans
        (QuadraticForm.hyperbolicSpace_add_equiv F 1 m)).trans eCast
    let eH : ((QuadraticForm.hyperbolicPlaneForm F).prod
        ((QuadraticForm.hyperbolicSpace F m).prod Q₀)).IsometryEquiv
        ((QuadraticForm.hyperbolicSpace F (m + 1)).prod Q₀) :=
      (QuadraticMap.IsometryEquiv.prodAssoc _ _ _).symm.trans
        (eLeft.prod (QuadraticMap.IsometryEquiv.refl Q₀))
    rw [← ncard_projectiveQuadric_isometryEquiv eH,
      ncard_projectiveQuadric_hyperbolicPlaneForm_prod, ih]
    have hcard : Nat.card (((Fin m → F) × (Fin m → F)) × W) =
        Nat.card F ^ (Module.finrank F W + 2 * m) := by
      have hW : Nat.card W = Nat.card F ^ Module.finrank F W :=
        Module.natCard_eq_pow_finrank (K := F) (V := W)
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, hW]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hcard]
    set q := Nat.card F
    set d := Module.finrank F W
    set S := ∑ i ∈ Finset.range m, q ^ i
    have hS : q * S + 1 = ∑ i ∈ Finset.range (m + 1), q ^ i := by
      rw [Finset.sum_range_succ']
      simp [S, Finset.mul_sum, pow_succ', add_comm]
    rcases m with _ | m
    · simp [S, q, d]; ring
    · have hexp1 : d + (m + 1) - 1 + 1 = d + (m + 2) - 1 := by omega
      have hpow1 : q * q ^ (d + (m + 1) - 1) = q ^ (d + (m + 2) - 1) := by
        rw [← pow_succ', hexp1]
      have hpow2 : q ^ (d + 2 * (m + 1)) = q ^ (d + (m + 2) - 1) * q ^ (m + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hS' : q ^ (m + 1) + S = ∑ i ∈ Finset.range (m + 2), q ^ i := by
        conv_rhs => rw [show m + 2 = (m + 1) + 1 from rfl, Finset.sum_range_succ, add_comm]
      rw [hpow2]
      calc q ^ (d + (m + 2) - 1) * q ^ (m + 1) +
            q * (q ^ (m + 1) * (projectiveQuadric Q₀).ncard +
              (q ^ (d + (m + 1) - 1) + 1) * S) + 1
          = q ^ (m + 2) * (projectiveQuadric Q₀).ncard +
              q ^ (d + (m + 2) - 1) * q ^ (m + 1) +
              (q * q ^ (d + (m + 1) - 1)) * S + (q * S + 1) := by
            rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
            ring
        _ = q ^ (m + 2) * (projectiveQuadric Q₀).ncard +
              q ^ (d + (m + 2) - 1) * (q ^ (m + 1) + S) + (q * S + 1) := by
            rw [hpow1]; ring
        _ = q ^ (m + 2) * (projectiveQuadric Q₀).ncard +
              (q ^ (d + (m + 2) - 1) + 1) * ∑ i ∈ Finset.range (m + 2), q ^ i := by
            rw [hS', ← hS]; ring

/-- Point cardinality of the standard finite hyperbolic quadric `Q^+(2m - 1, F)`:
`(q ^ (m - 1) + 1) * ∑ i < m, q ^ i`. -/
theorem ncard_projectiveQuadric_hyperbolicSpace (F : Type*) [Field F] [Finite F] (m : ℕ) :
    (projectiveQuadric (QuadraticForm.hyperbolicSpace F m)).ncard =
      (Nat.card F ^ (m - 1) + 1) * ∑ i ∈ Finset.range m, Nat.card F ^ i := by
  let e : ((QuadraticForm.hyperbolicSpace F m).prod (0 : QuadraticForm F (Fin 0 → F))).IsometryEquiv
      (QuadraticForm.hyperbolicSpace F m) :=
    QuadraticMap.IsometryEquiv.prodSubsingletonRight _ _
  rw [← ncard_projectiveQuadric_isometryEquiv e,
    ncard_projectiveQuadric_hyperbolicSpace_prod]
  have hzero : (projectiveQuadric (0 : QuadraticForm F (Fin 0 → F))).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext p
    exact isEmptyElim p
  rw [hzero, mul_zero, zero_add, Module.finrank_fin_fun, zero_add]

/-- Division form of `ncard_projectiveQuadric_hyperbolicSpace` for `1 ≤ m`:
`(q ^ (m - 1) + 1) * ((q ^ m - 1) / (q - 1))`. -/
theorem ncard_projectiveQuadric_hyperbolicSpace_div (F : Type*) [Field F] [Finite F] {m : ℕ} :
    (projectiveQuadric (QuadraticForm.hyperbolicSpace F m)).ncard =
      (Nat.card F ^ (m - 1) + 1) * ((Nat.card F ^ m - 1) / (Nat.card F - 1)) := by
  rw [ncard_projectiveQuadric_hyperbolicSpace]
  congr 1
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  have h := geom_sum_mul_sub_one (Nat.card F) m
  rw [← h, Nat.mul_div_cancel _ (by omega)]

/-- Point cardinality of `projectiveQuadric Q` for any finite-dimensional neutral quadratic form
of dimension `2 * m` over a finite field `F`. -/
theorem ncard_projectiveQuadric_of_isNeutral {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m : ℕ}
    (hdim : Module.finrank F V = 2 * m) :
    (projectiveQuadric Q).ncard =
      (Nat.card F ^ (m - 1) + 1) * ∑ i ∈ Finset.range m, Nat.card F ^ i := by
  obtain ⟨e⟩ := exists_isometryEquiv_hyperbolicSpace_of_isNeutral hN hdim
  rw [ncard_projectiveQuadric_isometryEquiv e, ncard_projectiveQuadric_hyperbolicSpace]

/-- Point cardinality of a parabolic quadric `Q(2m, F)` (`(hyperbolicSpace F m).prod Q₀` with
anisotropic 1-dimensional `Q₀`): `∑ i < 2 * m, q ^ i`. -/
theorem ncard_projectiveQuadric_parabolic {F W : Type*} [Field F] [Finite F] [AddCommGroup W]
    [Module F W] {Q₀ : QuadraticForm F W} (hdim : Module.finrank F W = 1) (han : Q₀.Anisotropic)
    (m : ℕ) :
    (projectiveQuadric ((QuadraticForm.hyperbolicSpace F m).prod Q₀)).ncard =
      ∑ i ∈ Finset.range (2 * m), Nat.card F ^ i := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite F
  have h0 : (projectiveQuadric Q₀).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro p hp
    exact p.rep_ne_zero (han p.rep (mem_projectiveQuadric_iff_rep.mp hp))
  rw [ncard_projectiveQuadric_hyperbolicSpace_prod, h0, mul_zero, zero_add, hdim]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 1 + (m + 1) - 1 = m + 1 by omega, add_mul, one_mul, Finset.mul_sum]
    conv_rhs => rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (pow_add _ _ _).symm

/-- Point cardinality of a finite elliptic quadric `Q^-(2m + 1, F)`
(`(hyperbolicSpace F m).prod Q₀` with anisotropic 2-dimensional `Q₀`):
`(q ^ (m + 1) + 1) * ∑ i < m, q ^ i`. -/
theorem ncard_projectiveQuadric_elliptic {F W : Type*} [Field F] [Finite F] [AddCommGroup W]
    [Module F W] {Q₀ : QuadraticForm F W} (hdim : Module.finrank F W = 2) (han : Q₀.Anisotropic)
    (m : ℕ) :
    (projectiveQuadric ((QuadraticForm.hyperbolicSpace F m).prod Q₀)).ncard =
      (Nat.card F ^ (m + 1) + 1) * ∑ i ∈ Finset.range m, Nat.card F ^ i := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite F
  have h0 : (projectiveQuadric Q₀).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro p hp
    exact p.rep_ne_zero (han p.rep (mem_projectiveQuadric_iff_rep.mp hp))
  rw [ncard_projectiveQuadric_hyperbolicSpace_prod, h0, mul_zero, zero_add, hdim]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2 + (m + 1) - 1 = m + 1 + 1 by omega]

end QuadricPointCount

/-! ### 2. Quadratic cones and orthogonal hyperbolic sections -/

section ConeAndSectionCount

/-- **General quadratic-cone point count**: if `W.submodule = S.submodule ⊔ C.submodule` is a
direct sum with `Q` vanishing on `S.submodule` and `Q (s + c) = Q c` for all `s ∈ S`, `c ∈ C`,
then `|W ∩ 𝒬(Q)| = ∑ i < dim S, q ^ i + q ^ (dim S) * |C ∩ 𝒬(Q)|`. -/
theorem ncard_cone_inter_projectiveQuadric {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {Q : QuadraticForm F V} {W S C : Subspace F V}
    [Module.Finite F S.submodule] [Module.Finite F C.submodule]
    (hdisj : Disjoint S.submodule C.submodule)
    (hsup : S.submodule ⊔ C.submodule = W.submodule)
    (hS : Q.IsTotallyIsotropic S.submodule)
    (hadd : ∀ s ∈ S.submodule, ∀ c ∈ C.submodule, Q (s + c) = Q c) :
    ((W : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      ∑ i ∈ Finset.range (Module.finrank F S.submodule), Nat.card F ^ i +
        Nat.card F ^ Module.finrank F S.submodule *
          ((C : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard := by
  have hW_fin : Module.Finite F W.submodule := by
    have : Module.Finite F (S.submodule ⊔ C.submodule : Submodule F V) := inferInstance
    rwa [hsup] at this
  have : Finite W.submodule := Module.finite_of_finite F
  have : Finite S.submodule := Module.finite_of_finite F
  have : Finite C.submodule := Module.finite_of_finite F
  let QW := Q.restrict W.submodule
  let QC := Q.restrict C.submodule
  have hW_inter :
      ((W : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = (projectiveQuadric QW).ncard := by
    conv_lhs => rw [← Subspace.submodule.symm_apply_apply W]
    exact ncard_projectivization_inter_of_isSimilitudeWith (LinearEquiv.refl F W.submodule)
      (Q := Q) (Q' := QW) (S := W.submodule) (u := 1) (fun x ↦ by simp [QW])
  have hC_inter :
      ((C : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = (projectiveQuadric QC).ncard := by
    conv_lhs => rw [← Subspace.submodule.symm_apply_apply C]
    exact ncard_projectivization_inter_of_isSimilitudeWith (LinearEquiv.refl F C.submodule)
      (Q := Q) (Q' := QC) (S := C.submodule) (u := 1) (fun x ↦ by simp [QC])
  classical
  let split : S.submodule × C.submodule →ₗ[F] W.submodule :=
    { toFun := fun ⟨s, c⟩ ↦ ⟨s.1 + c.1, hsup ▸ Submodule.add_mem_sup s.2 c.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
  have hsplit_bij : Function.Bijective split := by
    constructor
    · refine (injective_iff_map_eq_zero split).mpr fun ⟨s, c⟩ h ↦ ?_
      have h0 : s.1 + c.1 = 0 := congrArg Subtype.val h
      have hs_eq : s.1 = -c.1 := eq_neg_of_add_eq_zero_left h0
      have hs0 : s.1 = 0 := Submodule.disjoint_def.mp hdisj s.1 s.2
        (hs_eq ▸ C.submodule.neg_mem c.2)
      have hc0 : c.1 = 0 := by rw [hs0, zero_add] at h0; exact h0
      exact Prod.ext (Subtype.ext hs0) (Subtype.ext hc0)
    · intro ⟨w, hw⟩
      rw [← hsup] at hw
      obtain ⟨s, hs, c, hc, hsc⟩ := Submodule.mem_sup.mp hw
      exact ⟨(⟨s, hs⟩, ⟨c, hc⟩), Subtype.ext hsc⟩
  let e : (S.submodule × C.submodule) ≃ₗ[F] W.submodule := LinearEquiv.ofBijective split hsplit_bij
  let SW := {w : W.submodule // w ≠ 0 ∧ QW w = 0}
  let SA := {s : S.submodule // s ≠ 0} ⊕ (S.submodule × {c : C.submodule // c ≠ 0 ∧ QC c = 0})
  let φ : SW ≃ SA :=
    { toFun := fun ⟨w, hw0, hwQ⟩ ↦
        let sc := e.symm w
        if hc : sc.2 = 0 then
          .inl ⟨sc.1, fun hs0 ↦ hw0 (e.symm.injective (by
            rw [map_zero]
            exact Prod.ext hs0 hc))⟩
        else
          .inr ⟨sc.1, ⟨sc.2, hc, by
            have hw_eq : w = e sc := (e.apply_symm_apply w).symm
            have hQeq : QW w = QC sc.2 := by
              change Q w.1 = Q sc.2.1
              have hval : w.1 = sc.1.1 + sc.2.1 := congrArg Subtype.val hw_eq
              rw [hval]
              exact hadd sc.1.1 sc.1.2 sc.2.1 sc.2.2
            exact hQeq.symm.trans hwQ⟩⟩
      invFun := Sum.elim
        (fun ⟨s, hs0⟩ ↦ ⟨e (s, 0), fun h0 ↦
          hs0 (Prod.ext_iff.mp ((map_eq_zero_iff e e.injective).mp h0)).1, by
            change Q (s.1 + (0 : V)) = 0
            rw [add_zero]; exact hS.apply_eq_zero s.2⟩)
        (fun ⟨s, c, hc0, hcQ⟩ ↦ ⟨e (s, c), fun h0 ↦
          hc0 (Prod.ext_iff.mp ((map_eq_zero_iff e e.injective).mp h0)).2, by
            change Q (s.1 + c.1) = 0
            rw [hadd s.1 s.2 c.1 c.2]; exact hcQ⟩)
      left_inv := fun ⟨w, hw0, hwQ⟩ ↦ by
        dsimp only
        by_cases h : (e.symm w).2 = 0
        · rw [dite_eq_left h]
          apply Subtype.ext
          have hpair : ((e.symm w).1, (0 : C.submodule)) = e.symm w := Prod.ext rfl h.symm
          dsimp only [Sum.elim_inl]
          rw [hpair, e.apply_symm_apply]
        · rw [dite_eq_right h]
          apply Subtype.ext
          dsimp only [Sum.elim_inr]
          exact e.apply_symm_apply w
      right_inv := fun x ↦ by
        rcases x with ⟨s, hs0⟩ | ⟨s, c, hc0, hcQ⟩
        · dsimp only [Sum.elim_inl]
          have h0 : (e.symm (e (s, 0))).2 = 0 := by rw [e.symm_apply_apply]
          rw [dite_eq_left h0]
          refine congrArg Sum.inl (Subtype.ext ?_)
          dsimp only
          exact congrArg Prod.fst (e.symm_apply_apply (s, 0))
        · dsimp only [Sum.elim_inr]
          have hne : (e.symm (e (s, c))).2 ≠ 0 := by rw [e.symm_apply_apply]; exact hc0
          rw [dite_eq_right hne]
          refine congrArg Sum.inr (Prod.ext ?_ (Subtype.ext ?_))
          · dsimp only
            exact congrArg Prod.fst (e.symm_apply_apply (s, c))
          · dsimp only
            exact congrArg Prod.snd (e.symm_apply_apply (s, c)) }
  have hcard := Nat.card_congr φ
  rw [natCard_ne_zero_apply_eq_zero QW, Nat.card_sum, Nat.card_prod,
    natCard_ne_zero_apply_eq_zero QC] at hcard
  have hS_nz : Nat.card {s : S.submodule // s ≠ 0} =
      (Nat.card F - 1) * ∑ i ∈ Finset.range (Module.finrank F S.submodule), Nat.card F ^ i := by
    let eS : {s : S.submodule // s ≠ 0} ⊕ Unit ≃ S.submodule :=
      { toFun := Sum.elim Subtype.val (fun _ ↦ 0)
        invFun := fun s ↦ if hs : s = 0 then .inr () else .inl ⟨s, hs⟩
        left_inv := fun x ↦ by
          rcases x with ⟨s, hs⟩ | ⟨⟩
          · simp [hs]
          · simp
        right_inv := fun s ↦ by by_cases hs : s = 0 <;> simp [hs] }
    have h1 := Nat.card_congr eS
    rw [Nat.card_sum, Nat.card_unique (α := Unit),
      Module.natCard_eq_pow_finrank (K := F) (V := S.submodule)] at h1
    have h2 := geom_sum_mul_sub_one (Nat.card F) (Module.finrank F S.submodule)
    have hpow : 1 ≤ Nat.card F ^ Module.finrank F S.submodule :=
      Nat.one_le_pow _ _ Finite.one_lt_card.le
    rw [mul_comm] at h2
    omega
  rw [hS_nz, Module.natCard_eq_pow_finrank (K := F) (V := S.submodule)] at hcard
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hmul : (Nat.card F - 1) * (projectiveQuadric QW).ncard =
      (Nat.card F - 1) * (∑ i ∈ Finset.range (Module.finrank F S.submodule), Nat.card F ^ i +
        Nat.card F ^ Module.finrank F S.submodule * (projectiveQuadric QC).ncard) := by
    rw [hcard]; ring
  rw [hW_inter, hC_inter]
  exact mul_left_cancel₀ (by omega : Nat.card F - 1 ≠ 0) hmul

/-- Point count of the polar-orthogonal cone `S^⊥ ∩ 𝒬(Q)` of a totally isotropic subspace `S`
of dimension `k` in a `2m`-dimensional neutral finite quadratic space:
`∑ i < k, q ^ i + q ^ k * |Q^+(2(m - k) - 1, q)|`. -/
theorem ncard_polarOrthogonal_inter_projectiveQuadric_of_isTotallyIsotropic
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m k : ℕ} (hdim : Module.finrank F V = 2 * m)
    {S : Subspace F V} (hS : Q.IsTotallyIsotropic S.submodule)
    (hSdim : Module.finrank F S.submodule = k) :
    ((polarOrthogonal Q S : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      ∑ i ∈ Finset.range k, Nat.card F ^ i +
        Nat.card F ^ k * (projectiveQuadric (QuadraticForm.hyperbolicSpace F (m - k))).ncard := by
  obtain ⟨C, _, hdisj, hsup, _, _, ⟨eC⟩⟩ :=
    exists_totallyIsotropic_compl_isometryEquiv_hyperbolicSpace hN hdim hS hSdim
  have hcone := ncard_cone_inter_projectiveQuadric hdisj hsup hS fun s hs c hc ↦
    apply_add_eq_of_mem_submodule_polarOrthogonal hS hs
      (hsup ▸ Submodule.mem_sup_right hc)
  have hC_card : ((C : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      (projectiveQuadric (QuadraticForm.hyperbolicSpace F (m - k))).ncard := by
    conv_lhs => rw [← Subspace.submodule.symm_apply_apply C]
    exact ncard_projectivization_inter_of_isSimilitudeWith eC.toLinearEquiv (u := 1)
      (fun x ↦ by simp [eC.map_app])
  rwa [hSdim, hC_card] at hcone

/-- Point count of the tangent cone `p^⊥ ∩ 𝒬(Q)` at `p ∈ 𝒬(Q)` in a `2m`-dimensional neutral
finite quadratic space: `1 + q * |Q^+(2m - 3, q)|`. -/
theorem ncard_polarOrthogonal_inter_projectiveQuadric_point
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m : ℕ} (hdim : Module.finrank F V = 2 * m)
    {p : ℙ F V} (hp : p ∈ projectiveQuadric Q) :
    ((polarOrthogonal Q (Subspace.span {p}) : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      1 + Nat.card F * (projectiveQuadric (QuadraticForm.hyperbolicSpace F (m - 1))).ncard := by
  have hS : Q.IsTotallyIsotropic (Subspace.span {p}).submodule := by
    rw [Subspace.submodule_span_singleton]; exact isTotallyIsotropic_iff.mpr fun v hv ↦ hp v hv
  have hSdim : Module.finrank F (Subspace.span {p}).submodule = 1 := by
    rw [Subspace.submodule_span_singleton, ← p.mk_rep, submodule_mk]
    exact finrank_span_singleton p.rep_ne_zero
  simpa using ncard_polarOrthogonal_inter_projectiveQuadric_of_isTotallyIsotropic hN hdim hS hSdim

/-- Point count of `l^⊥ ∩ 𝒬(Q)` for a totally isotropic line `l ⊆ 𝒬(Q)` in a `2m`-dimensional
neutral finite quadratic space: `q + 1 + q ^ 2 * |Q^+(2m - 5, q)|`. -/
theorem ncard_polarOrthogonal_inter_projectiveQuadric_line
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m : ℕ} (hdim : Module.finrank F V = 2 * m)
    {l : Subspace F V} (hlQ : (l : Set (ℙ F V)) ⊆ projectiveQuadric Q)
    (hldim : Module.finrank F l.submodule = 2) :
    ((polarOrthogonal Q l : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      (Nat.card F + 1) +
        Nat.card F ^ 2 * (projectiveQuadric (QuadraticForm.hyperbolicSpace F (m - 2))).ncard := by
  have hTI : Q.IsTotallyIsotropic l.submodule :=
    (subset_projectiveQuadric_iff_isTotallyIsotropic l).mp hlQ
  have h := ncard_polarOrthogonal_inter_projectiveQuadric_of_isTotallyIsotropic hN hdim hTI hldim
  simpa [Finset.sum_range_succ, add_comm] using h

/-- Point count of `L^⊥ ∩ 𝒬(Q)` for a neutral subspace `L` of dimension `2 * k` inside a
`2m`-dimensional neutral quadratic space: `|Q^+(2(m - k) - 1, F)|`. -/
theorem ncard_polarOrthogonal_inter_projectiveQuadric_of_isNeutral
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m k : ℕ} (hdim : Module.finrank F V = 2 * m)
    {L : Subspace F V} (hLN : (Q.restrict L.submodule).IsNeutral)
    (hLdim : Module.finrank F L.submodule = 2 * k) :
    ((polarOrthogonal Q L : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      (projectiveQuadric (QuadraticForm.hyperbolicSpace F (m - k))).ncard := by
  obtain ⟨_, _, ⟨e⟩⟩ :=
    exists_compl_polarOrthogonal_isometryEquiv_hyperbolicSpace hN hdim hLN hLdim
  conv_lhs => rw [← Subspace.submodule.symm_apply_apply (polarOrthogonal Q L)]
  exact ncard_projectivization_inter_of_isSimilitudeWith e.toLinearEquiv (u := 1)
    (fun x ↦ by simp [e.map_app])

/-- Point count of `(p ∨ r)^⊥ ∩ 𝒬(Q)` for a secant line `joinLine p r`
(`¬ ArePolarOrthogonal Q p r`) in a `2m`-dimensional neutral quadratic space:
`|Q^+(2m - 3, F)|`. -/
theorem ncard_polarOrthogonal_inter_projectiveQuadric_secant
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m : ℕ} (hdim : Module.finrank F V = 2 * m)
    {p r : ℙ F V} (hp : p ∈ projectiveQuadric Q) (hr : r ∈ projectiveQuadric Q)
    (hpr : ¬ ArePolarOrthogonal Q p r) :
    ((polarOrthogonal Q (joinLine p r) : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      (projectiveQuadric (QuadraticForm.hyperbolicSpace F (m - 1))).ncard := by
  obtain ⟨hne, hLN⟩ := isNeutral_restrict_joinLine_of_not_arePolarOrthogonal hp hr hpr
  have hLdim : Module.finrank F (joinLine p r).submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hne
  exact ncard_polarOrthogonal_inter_projectiveQuadric_of_isNeutral hN hdim hLN hLdim

end ConeAndSectionCount

/-! ### 3. Subspace intersection, generator counts, and ovoid cardinality -/

section GeneratorAndOvoidCount

/-- Over any finite field `F`, every projective subspace `L` of underlying vector-space dimension
at least `3` intersects `projectiveQuadric Q` nontrivially. -/
theorem nonempty_inter_projectiveQuadric_of_three_le_finrank
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) {L : Subspace F V} (hL : 3 ≤ Module.finrank F L.submodule) :
    ((L : Set (ℙ F V)) ∩ projectiveQuadric Q).Nonempty := by
  obtain ⟨v, hv0, hvQ⟩ :=
    QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three (Q.restrict L.submodule) hL
  have hvV0 : (v : V) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  exact ⟨mk F v.1 hvV0, (Subspace.mem_submodule_iff L hvV0).mp v.2,
    (mk_mem_projectiveQuadric_iff hvV0).mpr hvQ⟩

private def generatorContainingPointEquivCompl {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V} (hN : Q.IsNeutral) {m : ℕ}
    (hdim : Module.finrank K V = 2 * (m + 1)) {p : ℙ K V} (hpQ : p ∈ projectiveQuadric Q)
    {C : Subspace K V}
    (hdisj : Disjoint (Subspace.span {p}).submodule C.submodule)
    (hsup : (Subspace.span {p}).submodule ⊔ C.submodule =
      (polarOrthogonal Q (Subspace.span {p})).submodule)
    (hCN : (Q.restrict C.submodule).IsNeutral) (hCdim : Module.finrank K C.submodule = 2 * m) :
    {G : Subspace K V // IsQuadricGenerator Q G ∧ p ∈ G} ≃
      {G_C : Subspace K C.submodule // IsQuadricGenerator (Q.restrict C.submodule) G_C} :=
  let L : Subspace K V := Subspace.span {p}
  have hLp : Q.IsTotallyIsotropic L.submodule := by
    rw [Subspace.submodule_span_singleton]; exact isTotallyIsotropic_iff.mpr fun v hv ↦ hpQ v hv
  have hLdim : Module.finrank K L.submodule = 1 := by
    rw [Subspace.submodule_span_singleton, ← p.mk_rep, submodule_mk]
    exact finrank_span_singleton p.rep_ne_zero
  { toFun := fun ⟨G, hG, hpG⟩ ↦
      let M : Submodule K C.submodule := (G.submodule ⊓ C.submodule).comap C.submodule.subtype
      ⟨M.projectivization, by
        rw [isQuadricGenerator_iff_finrank_eq hCN hCdim, Subspace.submodule.apply_symm_apply]
        have hG_prop := (isQuadricGenerator_iff_finrank_eq hN hdim).mp hG
        have hLG : L.submodule ≤ G.submodule :=
          Subspace.submodule.monotone (Subspace.span_le_subspace_iff.mpr (by
            rintro q rfl; exact hpG))
        have hG_le : G.submodule ≤ L.submodule ⊔ C.submodule := fun g hg ↦ by
          rw [hsup, submodule_polarOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
          exact fun u hu ↦ hG_prop.1.polar_eq_zero (hLG hu) hg
        have hG_split : L.submodule ⊔ (G.submodule ⊓ C.submodule) = G.submodule :=
          le_antisymm (sup_le hLG inf_le_left) fun g hg ↦ by
            obtain ⟨l, hl, c, hc, rfl⟩ := Submodule.mem_sup.mp (hG_le hg)
            exact Submodule.add_mem_sup hl ⟨by simpa using G.submodule.sub_mem hg (hLG hl), hc⟩
        have hM_map : M.map C.submodule.subtype = G.submodule ⊓ C.submodule :=
          Submodule.map_comap_eq_of_le (by simp)
        have hM_dim : Module.finrank K M = m := by
          have hdisj' : Disjoint L.submodule (G.submodule ⊓ C.submodule) :=
            hdisj.mono_right inf_le_right
          have h1 :=
            Submodule.finrank_sup_add_finrank_inf_eq L.submodule (G.submodule ⊓ C.submodule)
          rw [hG_split, hdisj'.eq_bot, _root_.finrank_bot, add_zero, hG_prop.2, hLdim] at h1
          have h2 := LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective C.submodule.subtype C.submodule.injective_subtype M)
          rw [hM_map] at h2; omega
        refine ⟨isTotallyIsotropic_iff.mpr fun x hx ↦ ?_, hM_dim⟩
        exact hG_prop.1.apply_eq_zero ((show (x : V) ∈ G.submodule ⊓ C.submodule from hx).1)⟩
    invFun := fun ⟨G_C, hGC⟩ ↦
      ⟨(L.submodule ⊔ G_C.submodule.map C.submodule.subtype).projectivization, by
        have hGC_prop := (isQuadricGenerator_iff_finrank_eq hCN hCdim).mp hGC
        have hTI : Q.IsTotallyIsotropic (L.submodule ⊔ G_C.submodule.map C.submodule.subtype) :=
          isTotallyIsotropic_iff.mpr fun z hz ↦ by
            obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
            obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hu
            have hcC : (c : V) ∈ (polarOrthogonal Q L).submodule :=
              hsup ▸ Submodule.mem_sup_right c.2
            have hpol : polar Q l ((Subspace.submodule C).subtype c) = 0 := by
              rw [submodule_polarOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff] at hcC
              exact hcC l hl
            have hcQ : Q ((Subspace.submodule C).subtype c) = 0 := hGC_prop.1.apply_eq_zero hc
            rw [QuadraticMap.map_add Q, hLp.apply_eq_zero hl, hcQ, hpol, add_zero, add_zero]
        have hdisj' : Disjoint L.submodule (G_C.submodule.map C.submodule.subtype) :=
          hdisj.mono_right (Submodule.map_subtype_le C.submodule G_C.submodule)
        have hmap_dim : Module.finrank K ↥(G_C.submodule.map C.submodule.subtype) = m := by
          have h2 := LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective C.submodule.subtype C.submodule.injective_subtype
              G_C.submodule)
          rw [← h2, hGC_prop.2]
        have hdim_sup : Module.finrank K ↥(L.submodule ⊔ G_C.submodule.map C.submodule.subtype) =
            m + 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq L.submodule
            (G_C.submodule.map C.submodule.subtype)
          rw [hdisj'.eq_bot, _root_.finrank_bot, add_zero, hLdim, hmap_dim] at h1
          omega
        refine ⟨?_, ?_⟩
        · rw [isQuadricGenerator_iff_finrank_eq hN hdim, Subspace.submodule.apply_symm_apply]
          exact ⟨hTI, hdim_sup⟩
        · have hpL : p.rep ∈ L.submodule := by
            have hmem : p ∈ L := Subspace.subset_span {p} rfl
            exact (Subspace.mem_submodule_iff L p.rep_ne_zero).mpr (by rwa [p.mk_rep])
          rw [← p.mk_rep, ← Subspace.mem_submodule_iff _ p.rep_ne_zero,
            Subspace.submodule.apply_symm_apply]
          exact Submodule.mem_sup_left hpL⟩
    left_inv := fun ⟨G, hG, hpG⟩ ↦ by
      apply Subtype.ext
      apply Subspace.submodule.injective
      simp_rw [Subspace.submodule.apply_symm_apply]
      have hLG : L.submodule ≤ G.submodule :=
        Subspace.submodule.monotone (Subspace.span_le_subspace_iff.mpr (by
          rintro q rfl; exact hpG))
      have hG_prop := (isQuadricGenerator_iff_finrank_eq hN hdim).mp hG
      have hG_le : G.submodule ≤ L.submodule ⊔ C.submodule := fun g hg ↦ by
        rw [hsup, submodule_polarOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
        exact fun u hu ↦ hG_prop.1.polar_eq_zero (hLG hu) hg
      have hmap : ((G.submodule ⊓ C.submodule).comap C.submodule.subtype).map C.submodule.subtype =
          G.submodule ⊓ C.submodule := Submodule.map_comap_eq_of_le (by simp)
      rw [hmap]
      refine le_antisymm (sup_le hLG inf_le_left) fun g hg ↦ ?_
      obtain ⟨l, hl, c, hc, rfl⟩ := Submodule.mem_sup.mp (hG_le hg)
      exact Submodule.add_mem_sup hl ⟨by simpa using G.submodule.sub_mem hg (hLG hl), hc⟩
    right_inv := fun ⟨G_C, hGC⟩ ↦ by
      apply Subtype.ext
      apply Subspace.submodule.injective
      simp_rw [Subspace.submodule.apply_symm_apply]
      have hmod : (L.submodule ⊔ G_C.submodule.map C.submodule.subtype) ⊓ C.submodule =
          G_C.submodule.map C.submodule.subtype := by
        rw [sup_comm, sup_inf_assoc_of_le L.submodule (Submodule.map_subtype_le C.submodule _),
          hdisj.eq_bot, sup_bot_eq]
      rw [hmod, Submodule.comap_map_eq_of_injective C.submodule.injective_subtype] }

private lemma natCard_isQuadricGenerator_aux :
    ∀ (m : ℕ) {F : Type*} [Field F] [Finite F] {V : Type*} [AddCommGroup V] [Module F V]
      [FiniteDimensional F V] {Q : QuadraticForm F V}, Q.IsNeutral →
      Module.finrank F V = 2 * m →
      Nat.card {G : Subspace F V // IsQuadricGenerator Q G} =
        ∏ i ∈ Finset.range m, (Nat.card F ^ i + 1)
  | 0, F, _, _, V, _, _, _, Q, hN, hdim => by
    have : Subsingleton V := Module.finrank_zero_iff.mp (by omega)
    let _ : Unique (Subspace F V) :=
      { default := ⊥
        uniq := fun G ↦ Subspace.submodule.injective (Subsingleton.elim _ _) }
    have hbot : IsQuadricGenerator Q (⊥ : Subspace F V) := by
      rw [isQuadricGenerator_iff_finrank_eq hN hdim, Subspace.submodule.map_bot]
      exact ⟨isTotallyIsotropic_bot, _root_.finrank_bot F V⟩
    let _ : Unique {G : Subspace F V // IsQuadricGenerator Q G} :=
      { default := ⟨⊥, hbot⟩
        uniq := fun G ↦ Subtype.ext (Unique.uniq _ G.1) }
    rw [Finset.prod_range_zero, Nat.card_unique]
  | m + 1, F, _, _, V, _, _, _, Q, hN, hdim => by
    have : Finite V := Module.finite_of_finite F
    let Pts := {p : ℙ F V // p ∈ projectiveQuadric Q}
    let Gens := {G : Subspace F V // IsQuadricGenerator Q G}
    let Pairs := {x : Pts × Gens // x.1.1 ∈ x.2.1}
    have hPairs_G :
        Nat.card Pairs = Nat.card Gens * ∑ i ∈ Finset.range (m + 1), Nat.card F ^ i := by
      let e : Pairs ≃ Σ G : Gens, {p : ℙ F V // p ∈ G.1} :=
        { toFun := fun ⟨⟨p, G⟩, hpG⟩ ↦ ⟨G, ⟨p.1, hpG⟩⟩
          invFun := fun ⟨G, p⟩ ↦ ⟨⟨⟨p.1, G.2.subset_projectiveQuadric p.2⟩, G⟩, p.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hcard_fib (G : Gens) :
          Nat.card {p : ℙ F V // p ∈ G.1} = ∑ i ∈ Finset.range (m + 1), Nat.card F ^ i := by
        have hGdim := ((isQuadricGenerator_iff_finrank_eq hN hdim).mp G.2).2
        have hsub : Nat.card {p : ℙ F V // p ∈ G.1} = Nat.card (ℙ F G.1.submodule) :=
          Nat.card_congr (Subspace.equivProjectivizationSubmodule G.1).symm
        rw [hsub, natCard_fin_geom_sum, hGdim]
      classical
      have : Fintype Gens := Fintype.ofFinite Gens
      have (G : Gens) : Fintype {p : ℙ F V // p ∈ G.1} := Fintype.ofFinite _
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hcard_fib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Nat.card_eq_fintype_card]
    have hPairs_P :
        Nat.card Pairs = Nat.card Pts * ∏ i ∈ Finset.range m, (Nat.card F ^ i + 1) := by
      let e : Pairs ≃ Σ p : Pts, {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} :=
        { toFun := fun ⟨⟨p, G⟩, hpG⟩ ↦ ⟨p, ⟨G.1, G.2, hpG⟩⟩
          invFun := fun ⟨p, G⟩ ↦ ⟨⟨p, ⟨G.1, G.2.1⟩⟩, G.2.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hcard_fib (p : Pts) :
          Nat.card {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} =
            ∏ i ∈ Finset.range m, (Nat.card F ^ i + 1) := by
        have hLp : Q.IsTotallyIsotropic (Subspace.span {p.1}).submodule := by
          rw [Subspace.submodule_span_singleton]
          exact isTotallyIsotropic_iff.mpr fun v hv ↦ p.2 v hv
        have hLdim : Module.finrank F (Subspace.span {p.1}).submodule = 1 := by
          rw [Subspace.submodule_span_singleton, ← p.1.mk_rep, submodule_mk]
          exact finrank_span_singleton p.1.rep_ne_zero
        obtain ⟨C, _, hdisj, hsup, hCN, hCdim, _⟩ :=
          exists_totallyIsotropic_compl_isometryEquiv_hyperbolicSpace hN hdim hLp hLdim
        have hCm : Module.finrank F C.submodule = 2 * m := by
          have : m + 1 - 1 = m := Nat.succ_sub_one m
          rwa [this] at hCdim
        have heq := generatorContainingPointEquivCompl hN hdim p.2 hdisj hsup hCN hCm
        rw [Nat.card_congr heq]
        exact natCard_isQuadricGenerator_aux m hCN hCm
      classical
      have : Fintype Pts := Fintype.ofFinite Pts
      have (p : Pts) : Fintype {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} :=
        Fintype.ofFinite _
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hcard_fib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Nat.card_eq_fintype_card]
    have hPts : Nat.card Pts =
        (Nat.card F ^ m + 1) * ∑ i ∈ Finset.range (m + 1), Nat.card F ^ i := by
      simpa [Pts, Nat.card_coe_set_eq] using ncard_projectiveQuadric_of_isNeutral hN hdim
    have hsum_pos : 0 < ∑ i ∈ Finset.range (m + 1), Nat.card F ^ i :=
      Finset.sum_pos' (fun _ _ ↦ pow_nonneg (Nat.zero_le _) _)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), by simp⟩
    have hmul : Nat.card Gens * ∑ i ∈ Finset.range (m + 1), Nat.card F ^ i =
        (∏ i ∈ Finset.range (m + 1), (Nat.card F ^ i + 1)) *
          ∑ i ∈ Finset.range (m + 1), Nat.card F ^ i := by
      rw [← hPairs_G, hPairs_P, hPts, Finset.prod_range_succ]
      ring
    exact mul_right_cancel₀ hsum_pos.ne' hmul

/-- Number of generators of any `2m`-dimensional neutral quadratic space over a finite field `F`:
`∏ i < m, (q ^ i + 1)`. -/
theorem ncard_isQuadricGenerator_of_isNeutral {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m : ℕ}
    (hdim : Module.finrank F V = 2 * m) :
    Nat.card {G : Subspace F V // IsQuadricGenerator Q G} =
      ∏ i ∈ Finset.range m, (Nat.card F ^ i + 1) :=
  natCard_isQuadricGenerator_aux m hN hdim

/-- Number of generators of the standard hyperbolic quadric `Q^+(2m - 1, F)`:
`∏ i < m, (q ^ i + 1)`. -/
theorem ncard_isQuadricGenerator_hyperbolicSpace (F : Type*) [Field F] [Finite F] (m : ℕ) :
    Nat.card {G : Subspace F ((Fin m → F) × (Fin m → F)) //
        IsQuadricGenerator (QuadraticForm.hyperbolicSpace F m) G} =
      ∏ i ∈ Finset.range m, (Nat.card F ^ i + 1) :=
  ncard_isQuadricGenerator_of_isNeutral (isNeutral_hyperbolicSpace F m)
    (by simp [Module.finrank_prod, two_mul])

/-- Number of generators containing a fixed point `p ∈ 𝒬(Q)` in a `2m`-dimensional neutral
finite quadratic space (`1 ≤ m`): `∏ i < m - 1, (q ^ i + 1)`. -/
theorem ncard_isQuadricGenerator_containing_point {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
    (hN : Q.IsNeutral) {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank F V = 2 * m)
    {p : ℙ F V} (hpQ : p ∈ projectiveQuadric Q) :
    Nat.card {G : Subspace F V // IsQuadricGenerator Q G ∧ p ∈ G} =
      ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hLp : Q.IsTotallyIsotropic (Subspace.span {p}).submodule := by
    rw [Subspace.submodule_span_singleton]; exact isTotallyIsotropic_iff.mpr fun v hv ↦ hpQ v hv
  have hLdim : Module.finrank F (Subspace.span {p}).submodule = 1 := by
    rw [Subspace.submodule_span_singleton, ← p.mk_rep, submodule_mk]
    exact finrank_span_singleton p.rep_ne_zero
  obtain ⟨C, _, hdisj, hsup, hCN, hCdim, _⟩ :=
    exists_totallyIsotropic_compl_isometryEquiv_hyperbolicSpace hN hdim hLp hLdim
  have hCk : Module.finrank F C.submodule = 2 * k := by
    have : k + 1 - 1 = k := Nat.succ_sub_one k
    rwa [this] at hCdim
  have heq := generatorContainingPointEquivCompl hN hdim hpQ hdisj hsup hCN hCk
  rw [Nat.card_congr heq, Nat.succ_sub_one]
  exact ncard_isQuadricGenerator_of_isNeutral hCN hCk

/-- Every ovoid of a `2m`-dimensional (`1 ≤ m`) neutral finite quadratic space has cardinality
`q ^ (m - 1) + 1`. -/
theorem IsQuadricOvoid.ncard_eq {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hN : Q.IsNeutral) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank F V = 2 * m) {O : Set (ℙ F V)} (hO : IsQuadricOvoid Q O) :
    O.ncard = Nat.card F ^ (m - 1) + 1 := by
  have : Finite V := Module.finite_of_finite F
  rw [isQuadricOvoid_iff] at hO
  let Gens := {G : Subspace F V // IsQuadricGenerator Q G}
  let Pairs := {x : O × Gens // x.1.1 ∈ x.2.1}
  have hPairs_G : Nat.card Pairs = Nat.card Gens := by
    refine Nat.card_congr (Equiv.ofBijective (fun x ↦ x.1.2) ⟨?_, fun G ↦ ?_⟩)
    · rintro ⟨⟨p₁, G₁⟩, hp₁⟩ ⟨⟨p₂, G₂⟩, hp₂⟩ hG
      dsimp only at hG
      subst hG
      obtain ⟨_, _, huniq⟩ := hO.2 G₁.1 G₁.2
      have hp : p₁ = p₂ := Subtype.ext ((huniq p₁.1 ⟨hp₁, p₁.2⟩).trans
        (huniq p₂.1 ⟨hp₂, p₂.2⟩).symm)
      subst hp; rfl
    · obtain ⟨p, ⟨hpG, hpO⟩, _⟩ := hO.2 G.1 G.2
      exact ⟨⟨⟨⟨p, hpO⟩, G⟩, hpG⟩, rfl⟩
  have hPairs_O :
      Nat.card Pairs = O.ncard * ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) := by
    let e : Pairs ≃ Σ p : O, {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} :=
      { toFun := fun ⟨⟨p, G⟩, hpG⟩ ↦ ⟨p, ⟨G.1, G.2, hpG⟩⟩
        invFun := fun ⟨p, G⟩ ↦ ⟨⟨p, ⟨G.1, G.2.1⟩⟩, G.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hfib (p : O) :
        Nat.card {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} =
          ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) :=
      ncard_isQuadricGenerator_containing_point hN hm hdim (hO.1 p.2)
    classical
    have : Fintype O := Fintype.ofFinite O
    have (p : O) : Fintype {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} :=
      Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hGens : Nat.card Gens =
      (Nat.card F ^ (m - 1) + 1) * ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) := by
    rw [ncard_isQuadricGenerator_of_isNeutral hN hdim]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_sub_one, Finset.prod_range_succ, mul_comm]
  have hprod_pos : 0 < ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) :=
    Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  have hmul : O.ncard * ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) =
      (Nat.card F ^ (m - 1) + 1) * ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) := by
    rw [← hPairs_O, hPairs_G, hGens]
  exact mul_right_cancel₀ hprod_pos.ne' hmul

/-- Converse characterization: in a `2m`-dimensional (`1 ≤ m`) neutral finite quadratic space,
every partial ovoid of cardinality `q ^ (m - 1) + 1` is an ovoid. -/
theorem IsPartialOvoid.isQuadricOvoid_of_ncard_eq {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V} (hN : Q.IsNeutral)
    {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank F V = 2 * m) {O : Set (ℙ F V)}
    (hO : IsPartialOvoid Q O) (hcard : O.ncard = Nat.card F ^ (m - 1) + 1) :
    IsQuadricOvoid Q O := by
  have : Finite V := Module.finite_of_finite F
  let Gens := {G : Subspace F V // IsQuadricGenerator Q G}
  let Pairs := {x : O × Gens // x.1.1 ∈ x.2.1}
  have hPairs_O :
      Nat.card Pairs = O.ncard * ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) := by
    let e : Pairs ≃ Σ p : O, {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} :=
      { toFun := fun ⟨⟨p, G⟩, hpG⟩ ↦ ⟨p, ⟨G.1, G.2, hpG⟩⟩
        invFun := fun ⟨p, G⟩ ↦ ⟨⟨p, ⟨G.1, G.2.1⟩⟩, G.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hfib (p : O) :
        Nat.card {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} =
          ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) :=
      ncard_isQuadricGenerator_containing_point hN hm hdim (hO.1 p.2)
    classical
    have : Fintype O := Fintype.ofFinite O
    have (p : O) : Fintype {G : Subspace F V // IsQuadricGenerator Q G ∧ p.1 ∈ G} :=
      Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hGens : Nat.card Gens =
      (Nat.card F ^ (m - 1) + 1) * ∏ i ∈ Finset.range (m - 1), (Nat.card F ^ i + 1) := by
    rw [ncard_isQuadricGenerator_of_isNeutral hN hdim]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_sub_one, Finset.prod_range_succ, mul_comm]
  have hPairs_eq_Gens : Nat.card Pairs = Nat.card Gens := by rw [hPairs_O, hcard, hGens]
  let fib (G : Gens) := {p : O // p.1 ∈ G.1}
  have hfib_subsingleton (G : Gens) : Subsingleton (fib G) := ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ by
    apply Subtype.ext
    apply Subtype.ext
    by_contra hne
    have hpol : ArePolarOrthogonal Q p₁.1 p₂.1 := by
      have hjoin : (joinLine p₁.1 p₂.1 : Set (ℙ F V)) ⊆ projectiveQuadric Q :=
        (SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨hp₁, hp₂⟩)).trans
          G.2.subset_projectiveQuadric
      exact (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal
        (hO.1 p₁.2) (hO.1 p₂.2)).mp hjoin
    exact hO.2 p₁.1 p₁.2 p₂.1 p₂.2 hne hpol⟩
  classical
  have : Fintype Gens := Fintype.ofFinite Gens
  have (G : Gens) : Fintype (fib G) := Fintype.ofFinite (fib G)
  have hPairs_G : Nat.card Pairs = ∑ G : Gens, Fintype.card (fib G) := by
    let e : Pairs ≃ Σ G : Gens, fib G :=
      { toFun := fun ⟨⟨p, G⟩, hpG⟩ ↦ ⟨G, ⟨p, hpG⟩⟩
        invFun := fun ⟨G, p⟩ ↦ ⟨⟨p.1, G⟩, p.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum_eq : ∑ G : Gens, Fintype.card (fib G) = ∑ _G : Gens, 1 := by
    rw [← hPairs_G, hPairs_eq_Gens, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  have hcard_one (G : Gens) : Fintype.card (fib G) = 1 := by
    by_contra hne
    have hle : ∀ G' : Gens, Fintype.card (fib G') ≤ 1 := fun G' ↦
      Fintype.card_le_one_iff_subsingleton.mpr (hfib_subsingleton G')
    have hlt : Fintype.card (fib G) < 1 := Nat.lt_of_le_of_ne (hle G) hne
    have hsum_lt : ∑ G' : Gens, Fintype.card (fib G') < ∑ _G' : Gens, 1 :=
      Finset.sum_lt_sum (fun G' _ ↦ hle G') ⟨G, Finset.mem_univ G, hlt⟩
    omega
  rw [isQuadricOvoid_iff]
  refine ⟨hO.1, fun G hG ↦ ?_⟩
  obtain ⟨⟨p, hpG⟩⟩ := Fintype.card_pos_iff.mp (by rw [hcard_one ⟨G, hG⟩]; omega)
  refine ⟨p.1, ⟨hpG, p.2⟩, fun q ⟨hqG, hqO⟩ ↦ ?_⟩
  exact congrArg (fun x : fib ⟨G, hG⟩ ↦ x.1.1)
    ((hfib_subsingleton ⟨G, hG⟩).elim ⟨⟨q, hqO⟩, hqG⟩ ⟨p, hpG⟩)

end GeneratorAndOvoidCount

/-! ### 4. Concrete `ZMod 2` witnesses on $Q^+(7, 2)$ -/

section Witnesses

/-- Concrete finite-field witness: `Q^+(7, 2)` (`hyperbolicSpace (ZMod 2) 4`) has `135`
points. -/
theorem ncard_projectiveQuadric_hyperbolicSpace_zmod_two_four :
    (projectiveQuadric (QuadraticForm.hyperbolicSpace (ZMod 2) 4)).ncard = 135 := by
  rw [ncard_projectiveQuadric_hyperbolicSpace, Nat.card_zmod]
  norm_num [Finset.sum_range_succ]

/-- Concrete finite-field witness: `Q^+(7, 2)` (`hyperbolicSpace (ZMod 2) 4`) has `270`
generators. -/
theorem ncard_isQuadricGenerator_hyperbolicSpace_zmod_two_four :
    Nat.card {G : Subspace (ZMod 2) ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) //
        IsQuadricGenerator (QuadraticForm.hyperbolicSpace (ZMod 2) 4) G} = 270 := by
  rw [ncard_isQuadricGenerator_hyperbolicSpace, Nat.card_zmod]
  norm_num [Finset.prod_range_succ]

end Witnesses

end Projectivization
