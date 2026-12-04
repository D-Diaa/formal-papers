module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3CanonicalNoether

/-!
# Birational Projections of Complex Function Field Linear Systems

Given a basepoint-free birational linear system `|D|` on a complex function field `F / ℂ`
of dimension `≥ 4`, this file proves `exists_birational_projection`: there exists a place `P`
such that `|D - P|` remains basepoint-free and birational (`systemField (D - P) = ⊤`).
-/

public section

open scoped IntermediateField
open TauCeti AlgebraicGeometry

namespace AlgebraicGeometry.K3Projective

noncomputable section

section BirationalProjection

variable {F : Type*} [Field F] [Algebra ℂ F]

private lemma eq_of_placeEval_eq_of_conductor (hF : IsFunctionField ℂ F)
    {m : ℕ} (hm : 0 < m) {x : Fin m → F} (hx0 : Transcendental ℂ (x ⟨0, hm⟩))
    {c : F} (hcA : c ∈ Algebra.adjoin ℂ (Set.range x)) (hc0 : c ≠ 0)
    (hcond : ∀ z ∈ holomorphyRing {P : Place ℂ F | ∀ i, x i ∈ P.integers},
      c * z ∈ Algebra.adjoin ℂ (Set.range x))
    {P Q : Place ℂ F} (hP : ∀ i, x i ∈ P.integers) (hQ : ∀ i, x i ∈ Q.integers)
    (hPc0 : P.ord c = 0)
    (hev : ∀ i, placeEval hF Q ⟨x i, hQ i⟩ = placeEval hF P ⟨x i, hP i⟩) :
    P = Q := by
  by_contra hPQ
  let A : Subalgebra ℂ F := Algebra.adjoin ℂ (Set.range x)
  let S₀ : Set (Place ℂ F) := {R : Place ℂ F | ∀ i, x i ∈ R.integers}
  have hT_ne : S₀ᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := Place.exists_ord_neg hF hx0
    exact ⟨R, fun hmem ↦ by have := R.mem_integers_iff_ord_nonneg.mp (hmem ⟨0, hm⟩); omega⟩
  have hAP : ∀ a ∈ A, a ∈ P.integers := fun a ha ↦
    adjoin_subset_integers (by rintro _ ⟨i, rfl⟩; exact hP i) ha
  have hAQ : ∀ a ∈ A, a ∈ Q.integers := fun a ha ↦
    adjoin_subset_integers (by rintro _ ⟨i, rfl⟩; exact hQ i) ha
  have hevA : ∀ a (ha : a ∈ A),
      placeEval hF Q ⟨a, hAQ a ha⟩ = placeEval hF P ⟨a, hAP a ha⟩ := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hev i
    | algebraMap α =>
      exact (placeEval_algebraMap hF Q α).trans (placeEval_algebraMap hF P α).symm
    | add u v hu hv ihu ihv =>
      have hQa := map_add (placeEval hF Q) ⟨u, hAQ u hu⟩ ⟨v, hAQ v hv⟩
      have hPa := map_add (placeEval hF P) ⟨u, hAP u hu⟩ ⟨v, hAP v hv⟩
      exact hQa.trans (by rw [ihu, ihv]; exact hPa.symm)
    | mul u v hu hv ihu ihv =>
      have hQm := map_mul (placeEval hF Q) ⟨u, hAQ u hu⟩ ⟨v, hAQ v hv⟩
      have hPm := map_mul (placeEval hF P) ⟨u, hAP u hu⟩ ⟨v, hAP v hv⟩
      exact hQm.trans (by rw [ihu, ihv]; exact hPm.symm)
  obtain ⟨z, hzB, hPz0, hQz1⟩ := exists_mem_holomorphyRing_ord_eq_zero_and_pos hF hT_ne
    (by simpa [S₀] using hP) (by simpa [S₀] using hQ) hPQ
  have hczA : c * z ∈ A := hcond z (by simpa only [S₀, compl_compl] using hzB)
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hQz1; omega
  have hcz_P0 : P.ord (c * z) = 0 := by rw [P.ord_mul hc0 hz0, hPc0, hPz0, zero_add]
  have hcz_Qpos : 0 < Q.ord (c * z) := by
    have hQc_nn : 0 ≤ Q.ord c := Q.mem_integers_iff_ord_nonneg.mp (hAQ c hcA)
    rw [Q.ord_mul hc0 hz0]; omega
  have hQ0 : placeEval hF Q ⟨c * z, hAQ _ hczA⟩ = 0 :=
    (placeEval_eq_zero_iff_ord_pos hF Q (mul_ne_zero hc0 hz0)).mpr hcz_Qpos
  have hPne0 : placeEval hF P ⟨c * z, hAP _ hczA⟩ ≠ 0 := fun h0 ↦ by
    have hpos := (placeEval_eq_zero_iff_ord_pos hF P (z := ⟨c * z, hAP _ hczA⟩)
      (mul_ne_zero hc0 hz0)).mp h0
    dsimp only at hpos
    omega
  exact hPne0 ((hevA (c * z) hczA).symm.trans hQ0)

lemma finiteDimensional_of_transcendental_mem (hF : IsFunctionField ℂ F)
    (K : IntermediateField ℂ F) {x : F} (hxK : x ∈ K) (hx : Transcendental ℂ x) :
    FiniteDimensional K F := by
  have _ : FiniteDimensional ℂ⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hle : ℂ⟮x⟯ ≤ K := IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hxK)
  let _ : Algebra ℂ⟮x⟯ K := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower ℂ⟮x⟯ K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact FiniteDimensional.right ℂ⟮x⟯ K F

lemma isFunctionField_intermediateField (hF : IsFunctionField ℂ F)
    (K : IntermediateField ℂ F) {x : F} (hxK : x ∈ K) (hx : Transcendental ℂ x) :
    IsFunctionField ℂ K := by
  have _ : FiniteDimensional K F := finiteDimensional_of_transcendental_mem hF K hxK hx
  have _ : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  exact hF.of_isAlgebraic_top

private lemma ord_sub_placeEval_eq_one_of_ramificationIdx_eq_one (hF : IsFunctionField ℂ F)
    {x : F} (hx : Transcendental ℂ x) {P : Place ℂ F} (hxP : x ∈ P.integers)
    (hram : Place.ramificationIdx ℂ⟮x⟯ P = 1) :
    P.ord (x - algebraMap ℂ F (placeEval hF P ⟨x, hxP⟩)) = 1 := by
  have _ : FiniteDimensional ℂ⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hK : IsFunctionField ℂ ℂ⟮x⟯ := hx.isFunctionField_adjoin
  set a := placeEval hF P ⟨x, hxP⟩
  let t : F := x - algebraMap ℂ F a
  have ht_tr : Transcendental ℂ t := fun halg ↦ hx <| by
    have : x = t + algebraMap ℂ F a := by simp [t]
    rw [this]; exact halg.add (isAlgebraic_algebraMap a)
  have ht0 : t ≠ 0 := fun h0 ↦ ht_tr (h0 ▸ isAlgebraic_zero)
  have htK_mem : t ∈ ℂ⟮x⟯ :=
    sub_mem (IntermediateField.mem_adjoin_simple_self ℂ x) (IntermediateField.algebraMap_mem _ a)
  let tK : ℂ⟮x⟯ := ⟨t, htK_mem⟩
  have htK0 : tK ≠ 0 := fun h0 ↦ ht0 (congrArg Subtype.val h0)
  have htK_tr : Transcendental ℂ tK := fun halg ↦
    ht_tr (IntermediateField.isAlgebraic_iff.mp halg)
  let u : ℂ⟮x⟯ˣ := Units.mk0 tK htK0
  have htop : ℂ⟮tK⟯ = (⊤ : IntermediateField ℂ ℂ⟮x⟯) := by
    apply le_antisymm le_top
    intro z _
    have hx_mem : (⟨x, IntermediateField.mem_adjoin_simple_self ℂ x⟩ : ℂ⟮x⟯) ∈ ℂ⟮tK⟯ := by
      have hEq : (⟨x, IntermediateField.mem_adjoin_simple_self ℂ x⟩ : ℂ⟮x⟯) =
          tK + algebraMap ℂ ℂ⟮x⟯ a := Subtype.ext (by simp [tK, t])
      rw [hEq]
      exact add_mem (IntermediateField.mem_adjoin_simple_self ℂ tK)
        (IntermediateField.algebraMap_mem _ a)
    have hle : ℂ⟮x⟯ ≤ (ℂ⟮tK⟯).map (IsScalarTower.toAlgHom ℂ ℂ⟮x⟯ F) :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact ⟨⟨x, IntermediateField.mem_adjoin_simple_self ℂ x⟩, hx_mem, rfl⟩)
    obtain ⟨w, hw, hweq⟩ := hle z.2
    have : w = z := Subtype.ext hweq
    rwa [← this]
  have hfin1 : Module.finrank ℂ⟮tK⟯ ℂ⟮x⟯ = 1 :=
    IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
  have hdeg_z : Divisor.degree (Divisor.zeros hK u) = 1 := by
    have h0 : Divisor.degree (Divisor.principal hK u) = 0 := Divisor.degree_principal hK u
    have hsub : Divisor.principal hK u = Divisor.zeros hK u - Divisor.poles hK u :=
      (Divisor.zeros_sub_poles hK u).symm
    have hdeg_p : Divisor.degree (Divisor.poles hK u) = 1 := by
      rw [Divisor.degree_poles hK u htK_tr]; exact_mod_cast hfin1
    rw [hsub, Divisor.degree_sub, hdeg_p] at h0
    omega
  have hP_ge1 : 1 ≤ P.ord t :=
    (P.mem_filtration_iff_le_ord ht0).mp (sub_placeEval_mem_filtration_one hF P ⟨x, hxP⟩)
  have hord_eq : P.ord t = (P.restrict ℂ ℂ⟮x⟯).ord tK := by
    have h := Place.ord_algebraMap_restrict (k := ℂ) (F := ℂ⟮x⟯) (P' := P) tK
    simpa [hram] using h
  have hle_deg : (P.restrict ℂ ℂ⟮x⟯).ord tK ≤ Divisor.degree (Divisor.zeros hK u) := by
    have hpt : (P.restrict ℂ ℂ⟮x⟯).ord tK • WeilDivisor.ofPoint (P.restrict ℂ ℂ⟮x⟯) ≤
        Divisor.zeros hK u := by
      intro R
      change WeilDivisor.coeff ((P.restrict ℂ ℂ⟮x⟯).ord tK •
          WeilDivisor.ofPoint (P.restrict ℂ ℂ⟮x⟯)) R ≤
        WeilDivisor.coeff (Divisor.zeros hK u) R
      rw [WeilDivisor.coeff_zsmul, Divisor.coeff_zeros]
      by_cases hR : R = P.restrict ℂ ℂ⟮x⟯
      · subst hR
        rw [WeilDivisor.coeff_ofPoint_self]
        change (P.restrict ℂ ℂ⟮x⟯).ord tK * 1 ≤ max ((P.restrict ℂ ℂ⟮x⟯).ord tK) 0
        omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hR, mul_zero]
        exact le_max_right _ _
    have hmono := Divisor.degree_le_of_le hpt
    have hdeg1 : (P.restrict ℂ ℂ⟮x⟯).degree = 1 :=
      (P.restrict ℂ ℂ⟮x⟯).degree_eq_one_of_isAlgClosed_of_isFunctionField hK
    simpa [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg1] using hmono
  change P.ord t = 1
  omega

private lemma birational_projection_badFibre_finite (hF : IsFunctionField ℂ F)
    {D' : Divisor ℂ F} {m : ℕ} (hm3 : 3 ≤ m) {x : Fin m → F}
    (hx₁ : Transcendental ℂ (x ⟨0, by omega⟩))
    (hlin3 : ∀ α β γ δ : ℂ,
      algebraMap ℂ F α + algebraMap ℂ F β * x ⟨0, by omega⟩ +
        algebraMap ℂ F γ * x ⟨1, by omega⟩ + algebraMap ℂ F δ * x ⟨2, by omega⟩ = 0 →
        α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0)
    {c : F} (hcA : c ∈ Algebra.adjoin ℂ (Set.range x)) (hc0 : c ≠ 0)
    (hcond : ∀ z ∈ holomorphyRing {P : Place ℂ F | ∀ i, x i ∈ P.integers},
      c * z ∈ Algebra.adjoin ℂ (Set.range x))
    {Q : Place ℂ F} (hQ_S₀ : ∀ i, x i ∈ Q.integers) (hQc0 : Q.ord c = 0)
    (hFP_eq : ∀ (P : Place ℂ F), (hPS₀ : ∀ i, x i ∈ P.integers) → D'.coeff P = 0 →
      systemField (D' - WeilDivisor.ofPoint P) =
        IntermediateField.adjoin ℂ (Set.range fun i : Fin m ↦
          (x i - algebraMap ℂ F (placeEval hF P ⟨x i, hPS₀ i⟩)) /
            (x ⟨0, by omega⟩ -
              algebraMap ℂ F (placeEval hF P ⟨x ⟨0, by omega⟩, hPS₀ ⟨0, by omega⟩⟩))))
    (R : Place ℂ F) (hRQ : R ≠ Q) :
    {P : Place ℂ F | ∃ (hPS₀ : ∀ i, x i ∈ P.integers)
      (_ : Algebra.IsIntegral (systemField (D' - WeilDivisor.ofPoint P)) F),
      D'.coeff P = 0 ∧
      placeEval hF P ⟨x ⟨0, by omega⟩, hPS₀ ⟨0, by omega⟩⟩ ≠
        placeEval hF Q ⟨x ⟨0, by omega⟩, hQ_S₀ ⟨0, by omega⟩⟩ ∧
      R.restrict ℂ (systemField (D' - WeilDivisor.ofPoint P)) =
        Q.restrict ℂ (systemField (D' - WeilDivisor.ofPoint P))}.Finite := by
  classical
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let x₁ := x i0
  let x₂ := x i1
  let b : Fin m → ℂ := fun i ↦ placeEval hF Q ⟨x i, hQ_S₀ i⟩
  let b₁ := b i0
  let b₂ := b i1
  by_cases hRS₀ : ∀ i, x i ∈ R.integers
  · let r : Fin m → ℂ := fun i ↦ placeEval hF R ⟨x i, hRS₀ i⟩
    by_cases hr0 : r i0 = b₁
    · have hex_j : ∃ j : Fin m, r j ≠ b j := by
        by_contra hall; push Not at hall
        exact hRQ (eq_of_placeEval_eq_of_conductor hF (by omega) hx₁ hcA hc0 hcond
          hQ_S₀ hRS₀ hQc0 hall).symm
      obtain ⟨j, hj⟩ := hex_j
      refine Set.finite_empty.subset fun P ⟨hPS₀, _, hDP0, ha0_ne, hres⟩ ↦ ?_
      let FP := systemField (D' - WeilDivisor.ofPoint P)
      let aP : Fin m → ℂ := fun i ↦ placeEval hF P ⟨x i, hPS₀ i⟩
      let uj : F := (x j - algebraMap ℂ F (aP j)) / (x₁ - algebraMap ℂ F (aP i0))
      have huj_FP : uj ∈ FP := by
        dsimp only [FP]; rw [hFP_eq P hPS₀ hDP0]
        exact IntermediateField.subset_adjoin ℂ _ ⟨j, rfl⟩
      have hdenQ0 : x₁ - algebraMap ℂ F (aP i0) ≠ 0 := fun h0 ↦ ha0_ne <| by
        have hsub : (⟨x₁ - algebraMap ℂ F (aP i0),
            sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers _)⟩ : Q.integers) = 0 := Subtype.ext h0
        have hev : placeEval hF Q ⟨x₁ - algebraMap ℂ F (aP i0),
            sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers _)⟩ = 0 := by rw [hsub, map_zero]
        have hmk : (⟨x₁ - algebraMap ℂ F (aP i0),
            sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers _)⟩ : Q.integers) =
            ⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0) := Subtype.ext rfl
        rw [hmk, map_sub, placeEval_algebraMap, sub_eq_zero] at hev
        exact hev.symm
      have hdenQ_ord : Q.ord (x₁ - algebraMap ℂ F (aP i0)) = 0 := by
        have hnn : 0 ≤ Q.ord (x₁ - algebraMap ℂ F (aP i0)) := Q.mem_integers_iff_ord_nonneg.mp
          (sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0)))
        have hnot : ¬ (0 < Q.ord (x₁ - algebraMap ℂ F (aP i0))) := fun hpos ↦ ha0_ne <| by
          have hev := (placeEval_eq_zero_iff_ord_pos hF Q
            (z := ⟨x₁ - algebraMap ℂ F (aP i0),
              sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0))⟩) hdenQ0).mpr hpos
          have hmk : (⟨x₁ - algebraMap ℂ F (aP i0),
              sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0))⟩ : Q.integers) =
              ⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0) := Subtype.ext rfl
          rw [hmk, map_sub, placeEval_algebraMap, sub_eq_zero] at hev
          exact hev.symm
        omega
      have hujQ_int : uj ∈ Q.integers := by
        rcases eq_or_ne (x j - algebraMap ℂ F (aP j)) 0 with h0 | h0
        · simp [uj, h0, zero_mem]
        · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hdenQ0, hdenQ_ord, sub_zero]
          exact Q.mem_integers_iff_ord_nonneg.mp (sub_mem (hQ_S₀ j) (Q.algebraMap_mem_integers _))
      have hu1_tr : Transcendental ℂ ((x₂ - algebraMap ℂ F (aP i1)) /
          (x₁ - algebraMap ℂ F (aP i0))) := fun halg ↦ by
        obtain ⟨α, hα⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
        have hEq : x₂ - algebraMap ℂ F (aP i1) =
            algebraMap ℂ F α * (x₁ - algebraMap ℂ F (aP i0)) := by
          have := congrArg (· * (x₁ - algebraMap ℂ F (aP i0))) hα.symm
          rwa [div_mul_cancel₀ _ hdenQ0] at this
        have hrel : algebraMap ℂ F (α * aP i0 - aP i1) + algebraMap ℂ F (-α) * x₁ +
            algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
          simp only [map_sub, map_mul, map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
          linear_combination hEq
        exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
      have hu1_FP : (x₂ - algebraMap ℂ F (aP i1)) / (x₁ - algebraMap ℂ F (aP i0)) ∈ FP := by
        dsimp only [FP]; rw [hFP_eq P hPS₀ hDP0]
        exact IntermediateField.subset_adjoin ℂ _ ⟨i1, rfl⟩
      have _ : FiniteDimensional FP F :=
        finiteDimensional_of_transcendental_mem hF FP hu1_FP hu1_tr
      obtain ⟨hujR_int, hev_eq⟩ := placeEval_eq_of_restrict_eq hF hres.symm
        (z := ⟨uj, huj_FP⟩) hujQ_int
      have hmulQ : placeEval hF Q ⟨uj, hujQ_int⟩ * (b₁ - aP i0) = b j - aP j := by
        have h1 : (⟨uj, hujQ_int⟩ : Q.integers) *
            (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0)) =
            ⟨x j, hQ_S₀ j⟩ - algebraMap ℂ Q.integers (aP j) := Subtype.ext <| by
          change uj * (x₁ - algebraMap ℂ F (aP i0)) = x j - algebraMap ℂ F (aP j)
          exact div_mul_cancel₀ _ hdenQ0
        simpa [map_mul, map_sub, placeEval_algebraMap, b, b₁] using congrArg (placeEval hF Q) h1
      have hmulR : placeEval hF R ⟨uj, hujR_int⟩ * (r i0 - aP i0) = r j - aP j := by
        have h1 : (⟨uj, hujR_int⟩ : R.integers) *
            (⟨x₁, hRS₀ i0⟩ - algebraMap ℂ R.integers (aP i0)) =
            ⟨x j, hRS₀ j⟩ - algebraMap ℂ R.integers (aP j) := Subtype.ext <| by
          change uj * (x₁ - algebraMap ℂ F (aP i0)) = x j - algebraMap ℂ F (aP j)
          exact div_mul_cancel₀ _ hdenQ0
        simpa [map_mul, map_sub, placeEval_algebraMap, r] using congrArg (placeEval hF R) h1
      rw [hr0, ← hev_eq, hmulQ] at hmulR
      exact hj (by linear_combination hmulR.symm)
    · let gR : F := algebraMap ℂ F (r i1 - b₂) * x₁ - algebraMap ℂ F (r i0 - b₁) * x₂ +
        algebraMap ℂ F (r i0 * b₂ - b₁ * r i1)
      refine ((Place.finite_setOf_ord_ne_zero hF (x₁ - algebraMap ℂ F (r i0))).union
        (Place.finite_setOf_ord_ne_zero hF gR)).subset fun P ⟨hPS₀, _, hDP0, ha0_ne, hres⟩ ↦ ?_
      let aP : Fin m → ℂ := fun i ↦ placeEval hF P ⟨x i, hPS₀ i⟩
      by_cases ha_r0 : aP i0 = r i0
      · left
        have hne0 : x₁ - algebraMap ℂ F (r i0) ≠ 0 := fun h0 ↦ by
          have hrel : algebraMap ℂ F (-r i0) + algebraMap ℂ F 1 * x₁ +
              algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
            simp only [map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
            linear_combination h0
          exact one_ne_zero (hlin3 _ _ _ _ hrel).2.1
        have hmem := sub_placeEval_mem_filtration_one hF P ⟨x₁, hPS₀ i0⟩
        change x₁ - algebraMap ℂ F (aP i0) ∈ P.filtration 1 at hmem
        rw [ha_r0] at hmem
        have h1 := (P.mem_filtration_iff_le_ord hne0).mp hmem
        change P.ord (x₁ - algebraMap ℂ F (r i0)) ≠ 0
        omega
      · right
        let FP := systemField (D' - WeilDivisor.ofPoint P)
        let u1 : F := (x₂ - algebraMap ℂ F (aP i1)) / (x₁ - algebraMap ℂ F (aP i0))
        have hu1_FP : u1 ∈ FP := by
          dsimp only [FP]; rw [hFP_eq P hPS₀ hDP0]
          exact IntermediateField.subset_adjoin ℂ _ ⟨i1, rfl⟩
        have hden0 : x₁ - algebraMap ℂ F (aP i0) ≠ 0 := fun h0 ↦ by
          have hrel : algebraMap ℂ F (-aP i0) + algebraMap ℂ F 1 * x₁ +
              algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
            simp only [map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
            linear_combination h0
          exact one_ne_zero (hlin3 _ _ _ _ hrel).2.1
        have hdenQ_ord : Q.ord (x₁ - algebraMap ℂ F (aP i0)) = 0 := by
          have hmem := sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0))
          have hnn : 0 ≤ Q.ord (x₁ - algebraMap ℂ F (aP i0)) :=
            Q.mem_integers_iff_ord_nonneg.mp hmem
          have hnot : ¬ (0 < Q.ord (x₁ - algebraMap ℂ F (aP i0))) := fun hpos ↦ ha0_ne <| by
            have hev := (placeEval_eq_zero_iff_ord_pos hF Q (z := ⟨_, hmem⟩) hden0).mpr hpos
            have hmk : (⟨_, hmem⟩ : Q.integers) =
                ⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0) := Subtype.ext rfl
            rw [hmk, map_sub, placeEval_algebraMap, sub_eq_zero] at hev; exact hev.symm
          omega
        have hu1Q_int : u1 ∈ Q.integers := by
          rcases eq_or_ne (x₂ - algebraMap ℂ F (aP i1)) 0 with h0 | h0
          · simp [u1, h0, zero_mem]
          · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hden0, hdenQ_ord, sub_zero]
            exact Q.mem_integers_iff_ord_nonneg.mp
              (sub_mem (hQ_S₀ i1) (Q.algebraMap_mem_integers _))
        have hu1_tr : Transcendental ℂ u1 := fun halg ↦ by
          obtain ⟨α, hα⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
          have hEq : x₂ - algebraMap ℂ F (aP i1) =
              algebraMap ℂ F α * (x₁ - algebraMap ℂ F (aP i0)) := by
            have := congrArg (· * (x₁ - algebraMap ℂ F (aP i0))) hα.symm
            rwa [div_mul_cancel₀ _ hden0] at this
          have hrel : algebraMap ℂ F (α * aP i0 - aP i1) + algebraMap ℂ F (-α) * x₁ +
              algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
            simp only [map_sub, map_mul, map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
            linear_combination hEq
          exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
        have _ : FiniteDimensional FP F :=
          finiteDimensional_of_transcendental_mem hF FP hu1_FP hu1_tr
        obtain ⟨hu1R_int, hev_eq⟩ := placeEval_eq_of_restrict_eq hF hres.symm
          (z := ⟨u1, hu1_FP⟩) hu1Q_int
        have hmulQ : placeEval hF Q ⟨u1, hu1Q_int⟩ * (b₁ - aP i0) = b₂ - aP i1 := by
          have h1 : (⟨u1, hu1Q_int⟩ : Q.integers) *
              (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0)) =
              ⟨x₂, hQ_S₀ i1⟩ - algebraMap ℂ Q.integers (aP i1) := Subtype.ext <| by
            change u1 * (x₁ - algebraMap ℂ F (aP i0)) = x₂ - algebraMap ℂ F (aP i1)
            exact div_mul_cancel₀ _ hden0
          simpa [map_mul, map_sub, placeEval_algebraMap, b, b₁, b₂] using
            congrArg (placeEval hF Q) h1
        have hmulR : placeEval hF R ⟨u1, hu1R_int⟩ * (r i0 - aP i0) = r i1 - aP i1 := by
          have h1 : (⟨u1, hu1R_int⟩ : R.integers) *
              (⟨x₁, hRS₀ i0⟩ - algebraMap ℂ R.integers (aP i0)) =
              ⟨x₂, hRS₀ i1⟩ - algebraMap ℂ R.integers (aP i1) := Subtype.ext <| by
            change u1 * (x₁ - algebraMap ℂ F (aP i0)) = x₂ - algebraMap ℂ F (aP i1)
            exact div_mul_cancel₀ _ hden0
          simpa [map_mul, map_sub, placeEval_algebraMap, r] using congrArg (placeEval hF R) h1
        have hcross : (b₂ - aP i1) * (r i0 - aP i0) = (r i1 - aP i1) * (b₁ - aP i0) := by
          rw [← hmulQ, ← hmulR, hev_eq]; ring
        have hgR_int : gR ∈ P.integers := add_mem (sub_mem
          (mul_mem (P.algebraMap_mem_integers _) (hPS₀ i0))
          (mul_mem (P.algebraMap_mem_integers _) (hPS₀ i1))) (P.algebraMap_mem_integers _)
        have hgR_ev : placeEval hF P ⟨gR, hgR_int⟩ = 0 := by
          have hmk : (⟨gR, hgR_int⟩ : P.integers) =
              algebraMap ℂ P.integers (r i1 - b₂) * ⟨x₁, hPS₀ i0⟩ -
              algebraMap ℂ P.integers (r i0 - b₁) * ⟨x₂, hPS₀ i1⟩ +
              algebraMap ℂ P.integers (r i0 * b₂ - b₁ * r i1) := Subtype.ext rfl
          rw [hmk, map_add, map_sub, map_mul, map_mul, placeEval_algebraMap,
            placeEval_algebraMap, placeEval_algebraMap]
          change (r i1 - b₂) * aP i0 - (r i0 - b₁) * aP i1 + (r i0 * b₂ - b₁ * r i1) = 0
          linear_combination hcross
        have hgR0 : gR ≠ 0 := fun h0 ↦ by
          have hrel : algebraMap ℂ F (r i0 * b₂ - b₁ * r i1) +
              algebraMap ℂ F (r i1 - b₂) * x₁ + algebraMap ℂ F (-(r i0 - b₁)) * x₂ +
              algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
            simp only [map_neg, map_zero, zero_mul, add_zero]
            linear_combination h0
          exact hr0 (sub_eq_zero.mp (neg_eq_zero.mp (hlin3 _ _ _ _ hrel).2.2.1))
        have hpos := (placeEval_eq_zero_iff_ord_pos hF P hgR0).mp hgR_ev
        dsimp only at hpos
        change P.ord gR ≠ 0
        omega
  · push Not at hRS₀
    obtain ⟨j₀, hj₀⟩ := hRS₀
    have hord_neg : R.ord (x j₀) < 0 := by
      by_contra hge; exact hj₀ (R.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hge))
    by_cases hmin : ∀ j : Fin m, R.ord x₁ ≤ R.ord (x j)
    · have hx₁R_neg : R.ord x₁ < 0 := lt_of_le_of_lt (hmin j₀) hord_neg
      have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hx₁R_neg; omega
      have hrat_int : x₂ / x₁ ∈ R.integers := by
        rcases eq_or_ne x₂ 0 with h0 | h0
        · simp [h0, zero_mem]
        · rw [R.mem_integers_iff_ord_nonneg, R.ord_div h0 hx₁0]
          have h1 := hmin i1; change R.ord x₁ ≤ R.ord x₂ at h1; omega
      let μ : ℂ := placeEval hF R ⟨x₂ / x₁, hrat_int⟩
      let gR : F := (x₂ - algebraMap ℂ F b₂) - algebraMap ℂ F μ * (x₁ - algebraMap ℂ F b₁)
      refine (Place.finite_setOf_ord_ne_zero hF gR).subset fun P ⟨hPS₀, _, hDP0, ha0_ne, hres⟩ ↦ ?_
      let aP : Fin m → ℂ := fun i ↦ placeEval hF P ⟨x i, hPS₀ i⟩
      let FP := systemField (D' - WeilDivisor.ofPoint P)
      let u1 : F := (x₂ - algebraMap ℂ F (aP i1)) / (x₁ - algebraMap ℂ F (aP i0))
      have hu1_FP : u1 ∈ FP := by
        dsimp only [FP]; rw [hFP_eq P hPS₀ hDP0]
        exact IntermediateField.subset_adjoin ℂ _ ⟨i1, rfl⟩
      have hden0 : x₁ - algebraMap ℂ F (aP i0) ≠ 0 := fun h0 ↦ by
        have hrel : algebraMap ℂ F (-aP i0) + algebraMap ℂ F 1 * x₁ +
            algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
          simp only [map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
          linear_combination h0
        exact one_ne_zero (hlin3 _ _ _ _ hrel).2.1
      have hdenQ_ord : Q.ord (x₁ - algebraMap ℂ F (aP i0)) = 0 := by
        have hmem := sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0))
        have hnn : 0 ≤ Q.ord (x₁ - algebraMap ℂ F (aP i0)) :=
          Q.mem_integers_iff_ord_nonneg.mp hmem
        have hnot : ¬ (0 < Q.ord (x₁ - algebraMap ℂ F (aP i0))) := fun hpos ↦ ha0_ne <| by
          have hev := (placeEval_eq_zero_iff_ord_pos hF Q (z := ⟨_, hmem⟩) hden0).mpr hpos
          have hmk : (⟨_, hmem⟩ : Q.integers) =
              ⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0) := Subtype.ext rfl
          rw [hmk, map_sub, placeEval_algebraMap, sub_eq_zero] at hev; exact hev.symm
        omega
      have hu1Q_int : u1 ∈ Q.integers := by
        rcases eq_or_ne (x₂ - algebraMap ℂ F (aP i1)) 0 with h0 | h0
        · simp [u1, h0, zero_mem]
        · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hden0, hdenQ_ord, sub_zero]
          exact Q.mem_integers_iff_ord_nonneg.mp
            (sub_mem (hQ_S₀ i1) (Q.algebraMap_mem_integers _))
      have hu1_tr : Transcendental ℂ u1 := fun halg ↦ by
        obtain ⟨α, hα⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
        have hEq : x₂ - algebraMap ℂ F (aP i1) =
            algebraMap ℂ F α * (x₁ - algebraMap ℂ F (aP i0)) := by
          have := congrArg (· * (x₁ - algebraMap ℂ F (aP i0))) hα.symm
          rwa [div_mul_cancel₀ _ hden0] at this
        have hrel : algebraMap ℂ F (α * aP i0 - aP i1) + algebraMap ℂ F (-α) * x₁ +
            algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
          simp only [map_sub, map_mul, map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
          linear_combination hEq
        exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
      have _ : FiniteDimensional FP F :=
        finiteDimensional_of_transcendental_mem hF FP hu1_FP hu1_tr
      obtain ⟨hu1R_int, hev_eq⟩ := placeEval_eq_of_restrict_eq hF hres.symm
        (z := ⟨u1, hu1_FP⟩) hu1Q_int
      have hinv_int : x₁⁻¹ ∈ R.integers := by
        rw [R.mem_integers_iff_ord_nonneg, R.ord_inv]; omega
      have hinv_ev : placeEval hF R ⟨x₁⁻¹, hinv_int⟩ = 0 :=
        (placeEval_eq_zero_iff_ord_pos hF R (inv_ne_zero hx₁0)).mpr (by rw [R.ord_inv]; omega)
      have hu1R_eq : placeEval hF R ⟨u1, hu1R_int⟩ = μ := by
        have h1 : (⟨u1, hu1R_int⟩ : R.integers) *
            (1 - algebraMap ℂ R.integers (aP i0) * ⟨x₁⁻¹, hinv_int⟩) =
            ⟨x₂ / x₁, hrat_int⟩ - algebraMap ℂ R.integers (aP i1) * ⟨x₁⁻¹, hinv_int⟩ :=
          Subtype.ext <| by
            change u1 * (1 - algebraMap ℂ F (aP i0) * x₁⁻¹) =
              x₂ / x₁ - algebraMap ℂ F (aP i1) * x₁⁻¹
            have hfac : 1 - algebraMap ℂ F (aP i0) * x₁⁻¹ =
                (x₁ - algebraMap ℂ F (aP i0)) / x₁ := by field_simp [hx₁0]
            rw [hfac]; dsimp only [u1]; field_simp [hx₁0, hden0]
        simpa [map_mul, map_sub, map_one, placeEval_algebraMap, hinv_ev, μ] using
          congrArg (placeEval hF R) h1
      have hmulQ : placeEval hF Q ⟨u1, hu1Q_int⟩ * (b₁ - aP i0) = b₂ - aP i1 := by
        have h1 : (⟨u1, hu1Q_int⟩ : Q.integers) *
            (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0)) =
            ⟨x₂, hQ_S₀ i1⟩ - algebraMap ℂ Q.integers (aP i1) := Subtype.ext <| by
          change u1 * (x₁ - algebraMap ℂ F (aP i0)) = x₂ - algebraMap ℂ F (aP i1)
          exact div_mul_cancel₀ _ hden0
        simpa [map_mul, map_sub, placeEval_algebraMap, b, b₁, b₂] using congrArg (placeEval hF Q) h1
      rw [hev_eq, hu1R_eq] at hmulQ
      have hgR_int : gR ∈ P.integers := sub_mem (sub_mem (hPS₀ i1) (P.algebraMap_mem_integers _))
        (mul_mem (P.algebraMap_mem_integers _) (sub_mem (hPS₀ i0) (P.algebraMap_mem_integers _)))
      have hgR_ev : placeEval hF P ⟨gR, hgR_int⟩ = 0 := by
        have hmk : (⟨gR, hgR_int⟩ : P.integers) =
            (⟨x₂, hPS₀ i1⟩ - algebraMap ℂ P.integers b₂) -
              algebraMap ℂ P.integers μ * (⟨x₁, hPS₀ i0⟩ - algebraMap ℂ P.integers b₁) :=
          Subtype.ext rfl
        rw [hmk, map_sub, map_sub, map_mul, map_sub, placeEval_algebraMap,
          placeEval_algebraMap, placeEval_algebraMap]
        change (aP i1 - b₂) - μ * (aP i0 - b₁) = 0
        linear_combination hmulQ
      have hgR0 : gR ≠ 0 := fun h0 ↦ by
        have hrel : algebraMap ℂ F (μ * b₁ - b₂) + algebraMap ℂ F (-μ) * x₁ +
            algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
          have : algebraMap ℂ F (μ * b₁ - b₂) + algebraMap ℂ F (-μ) * x₁ +
              algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = gR := by
            simp only [gR, map_sub, map_mul, map_neg, map_one, map_zero]; ring
          rw [this, h0]
        exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
      have hpos := (placeEval_eq_zero_iff_ord_pos hF P hgR0).mp hgR_ev
      dsimp only at hpos
      change P.ord gR ≠ 0
      omega
    · push Not at hmin
      obtain ⟨j, hj⟩ := hmin
      have hex_j' : ∃ j' : Fin m, R.ord (x j') < 0 ∧ R.ord (x j') < R.ord x₁ := by
        by_cases hlt : R.ord (x j) < 0
        · exact ⟨j, hlt, hj⟩
        · exact ⟨j₀, hord_neg, lt_of_lt_of_le hord_neg (le_trans (not_lt.mp hlt) hj.le)⟩
      obtain ⟨j', hj'_neg, hj'_lt⟩ := hex_j'
      refine Set.finite_empty.subset fun P ⟨hPS₀, _, hDP0, ha0_ne, hres⟩ ↦ ?_
      let aP : Fin m → ℂ := fun i ↦ placeEval hF P ⟨x i, hPS₀ i⟩
      let FP := systemField (D' - WeilDivisor.ofPoint P)
      let uj : F := (x j' - algebraMap ℂ F (aP j')) / (x₁ - algebraMap ℂ F (aP i0))
      have huj_FP : uj ∈ FP := by
        dsimp only [FP]; rw [hFP_eq P hPS₀ hDP0]
        exact IntermediateField.subset_adjoin ℂ _ ⟨j', rfl⟩
      have hden0 : x₁ - algebraMap ℂ F (aP i0) ≠ 0 := fun h0 ↦ by
        have hrel : algebraMap ℂ F (-aP i0) + algebraMap ℂ F 1 * x₁ +
            algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
          simp only [map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
          linear_combination h0
        exact one_ne_zero (hlin3 _ _ _ _ hrel).2.1
      have hdenQ_ord : Q.ord (x₁ - algebraMap ℂ F (aP i0)) = 0 := by
        have hnn : 0 ≤ Q.ord (x₁ - algebraMap ℂ F (aP i0)) := Q.mem_integers_iff_ord_nonneg.mp
          (sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0)))
        have hnot : ¬ (0 < Q.ord (x₁ - algebraMap ℂ F (aP i0))) := fun hpos ↦ ha0_ne <| by
          have hev := (placeEval_eq_zero_iff_ord_pos hF Q
            (z := ⟨x₁ - algebraMap ℂ F (aP i0),
              sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0))⟩) hden0).mpr hpos
          have hmk : (⟨x₁ - algebraMap ℂ F (aP i0),
              sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers (aP i0))⟩ : Q.integers) =
              ⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers (aP i0) := Subtype.ext rfl
          rw [hmk, map_sub, placeEval_algebraMap, sub_eq_zero] at hev
          exact hev.symm
        omega
      have hujQ_int : uj ∈ Q.integers := by
        rcases eq_or_ne (x j' - algebraMap ℂ F (aP j')) 0 with h0 | h0
        · simp [uj, h0, zero_mem]
        · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hden0, hdenQ_ord, sub_zero]
          exact Q.mem_integers_iff_ord_nonneg.mp
            (sub_mem (hQ_S₀ j') (Q.algebraMap_mem_integers _))
      have hu1_tr : Transcendental ℂ ((x₂ - algebraMap ℂ F (aP i1)) /
          (x₁ - algebraMap ℂ F (aP i0))) := fun halg ↦ by
        obtain ⟨α, hα⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
        have hEq : x₂ - algebraMap ℂ F (aP i1) =
            algebraMap ℂ F α * (x₁ - algebraMap ℂ F (aP i0)) := by
          have := congrArg (· * (x₁ - algebraMap ℂ F (aP i0))) hα.symm
          rwa [div_mul_cancel₀ _ hden0] at this
        have hrel : algebraMap ℂ F (α * aP i0 - aP i1) + algebraMap ℂ F (-α) * x₁ +
            algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x ⟨2, by omega⟩ = 0 := by
          simp only [map_sub, map_mul, map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
          linear_combination hEq
        exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
      have hu1_FP : (x₂ - algebraMap ℂ F (aP i1)) / (x₁ - algebraMap ℂ F (aP i0)) ∈ FP := by
        dsimp only [FP]; rw [hFP_eq P hPS₀ hDP0]
        exact IntermediateField.subset_adjoin ℂ _ ⟨i1, rfl⟩
      have _ : FiniteDimensional FP F :=
        finiteDimensional_of_transcendental_mem hF FP hu1_FP hu1_tr
      have hujR_int : uj ∈ R.integers :=
        (placeEval_eq_of_restrict_eq hF hres.symm (z := ⟨uj, huj_FP⟩) hujQ_int).1
      have hnum_ord : R.ord (x j' - algebraMap ℂ F (aP j')) = R.ord (x j') := by
        rcases eq_or_ne (aP j') 0 with h0 | h0
        · simp [h0]
        · have hlt : R.ord (x j') < R.ord (algebraMap ℂ F (aP j')) := by
            rw [R.ord_algebraMap]; exact hj'_neg
          have hxj0 : x j' ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at hj'_neg; omega
          have halg0 : algebraMap ℂ F (aP j') ≠ 0 := fun h ↦
            h0 ((algebraMap ℂ F).injective (h.trans (map_zero _).symm))
          rw [sub_eq_add_neg, R.ord_add_eq_min_of_ord_ne hxj0 (neg_ne_zero.mpr halg0)
            (by rw [R.ord_neg]; omega), min_eq_left (by rw [R.ord_neg]; omega)]
      have hnum0 : x j' - algebraMap ℂ F (aP j') ≠ 0 := fun h0 ↦ by
        rw [h0, Place.ord_zero] at hnum_ord; omega
      have hdenR_ge : R.ord (x j') < R.ord (x₁ - algebraMap ℂ F (aP i0)) := by
        have h1 : x₁ - algebraMap ℂ F (aP i0) ∈ R.filtration (min (R.ord x₁) 0) :=
          sub_mem (R.filtration_antitone (min_le_left _ _) (R.mem_filtration_ord x₁))
            (R.filtration_antitone (min_le_right _ _)
              (R.mem_filtration_zero_iff.mpr (R.algebraMap_mem_integers _)))
        have h2 := (R.mem_filtration_iff_le_ord hden0).mp h1
        omega
      have huj_ord : R.ord uj < 0 := by rw [R.ord_div hnum0 hden0, hnum_ord]; omega
      have := R.mem_integers_iff_ord_nonneg.mp hujR_int
      omega

private lemma birational_projection_contradiction (hF : IsFunctionField ℂ F)
    {D' : Divisor ℂ F} {m : ℕ} (hm3 : 3 ≤ m) {x : Fin m → F}
    (hx_mem : ∀ i, x i ∈ riemannRochSpace D')
    (hx₁ : Transcendental ℂ (x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm3⟩))
    [Algebra.IsSeparable ℂ⟮x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm3⟩⟯ F]
    (hlin3 : ∀ α β γ δ : ℂ,
      algebraMap ℂ F α + algebraMap ℂ F β * x ⟨0, by omega⟩ +
        algebraMap ℂ F γ * x ⟨1, by omega⟩ + algebraMap ℂ F δ * x ⟨2, by omega⟩ = 0 →
        α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0)
    {c : F} (hcA : c ∈ Algebra.adjoin ℂ (Set.range x)) (hc0 : c ≠ 0)
    (hcond : ∀ z ∈ holomorphyRing {P : Place ℂ F | ∀ i, x i ∈ P.integers},
      c * z ∈ Algebra.adjoin ℂ (Set.range x))
    {Q P : Place ℂ F} (hQ_S₀ : ∀ i, x i ∈ Q.integers)
    (hQx₂'_int : derivativeOfSeparating hx₁ (x ⟨1, by omega⟩) ∈ Q.integers)
    (hQx₃'_int : derivativeOfSeparating hx₁ (x ⟨2, by omega⟩) ∈ Q.integers)
    (hQram : Place.ramificationIdx ℂ⟮x ⟨0, by omega⟩⟯ Q = 1)
    (hP_S₀ : ∀ i, x i ∈ P.integers) (hDP0 : D'.coeff P = 0) (hPc0 : P.ord c = 0)
    (hPx₂'0 : P.ord (derivativeOfSeparating hx₁ (x ⟨1, by omega⟩)) = 0)
    (hPram : Place.ramificationIdx ℂ⟮x ⟨0, by omega⟩⟯ P = 1)
    (hP_x1b1 : P.ord (x ⟨0, by omega⟩ -
      algebraMap ℂ F (placeEval hF Q ⟨x ⟨0, by omega⟩, hQ_S₀ ⟨0, by omega⟩⟩)) = 0)
    (hFP_eq : ∀ (R : Place ℂ F), (hRS₀ : ∀ i, x i ∈ R.integers) → D'.coeff R = 0 →
      systemField (D' - WeilDivisor.ofPoint R) =
        IntermediateField.adjoin ℂ (Set.range fun i : Fin m ↦
          (x i - algebraMap ℂ F (placeEval hF R ⟨x i, hRS₀ i⟩)) /
            (x ⟨0, by omega⟩ -
              algebraMap ℂ F (placeEval hF R ⟨x ⟨0, by omega⟩, hRS₀ ⟨0, by omega⟩⟩))))
    {L₁ L₂ W₀ f_tan : F}
    (hL₁_def : L₁ = (x ⟨1, by omega⟩ -
      algebraMap ℂ F (placeEval hF Q ⟨x ⟨1, by omega⟩, hQ_S₀ ⟨1, by omega⟩⟩)) -
      algebraMap ℂ F (placeEval hF Q ⟨derivativeOfSeparating hx₁ (x ⟨1, by omega⟩), hQx₂'_int⟩) *
        (x ⟨0, by omega⟩ - algebraMap ℂ F (placeEval hF Q ⟨x ⟨0, by omega⟩, hQ_S₀ ⟨0, by omega⟩⟩)))
    (hL₂_def : L₂ = (x ⟨2, by omega⟩ -
      algebraMap ℂ F (placeEval hF Q ⟨x ⟨2, by omega⟩, hQ_S₀ ⟨2, by omega⟩⟩)) -
      algebraMap ℂ F (placeEval hF Q ⟨derivativeOfSeparating hx₁ (x ⟨2, by omega⟩), hQx₃'_int⟩) *
        (x ⟨0, by omega⟩ - algebraMap ℂ F (placeEval hF Q ⟨x ⟨0, by omega⟩, hQ_S₀ ⟨0, by omega⟩⟩)))
    (hDxL₁ : derivativeOfSeparating hx₁ L₁ = derivativeOfSeparating hx₁ (x ⟨1, by omega⟩) -
      algebraMap ℂ F (placeEval hF Q ⟨derivativeOfSeparating hx₁ (x ⟨1, by omega⟩), hQx₂'_int⟩))
    (hDxL₂ : derivativeOfSeparating hx₁ L₂ = derivativeOfSeparating hx₁ (x ⟨2, by omega⟩) -
      algebraMap ℂ F (placeEval hF Q ⟨derivativeOfSeparating hx₁ (x ⟨2, by omega⟩), hQx₃'_int⟩))
    (hW₀_def : W₀ = derivativeOfSeparating hx₁ L₂ * L₁ - L₂ * derivativeOfSeparating hx₁ L₁)
    (hf_tan_def : f_tan = derivativeOfSeparating hx₁ (x ⟨1, by omega⟩) *
      (algebraMap ℂ F (placeEval hF Q ⟨x ⟨0, by omega⟩, hQ_S₀ ⟨0, by omega⟩⟩) - x ⟨0, by omega⟩) -
      (algebraMap ℂ F (placeEval hF Q ⟨x ⟨1, by omega⟩, hQ_S₀ ⟨1, by omega⟩⟩) - x ⟨1, by omega⟩))
    (hL₁0 : L₁ ≠ 0) (hW₀0 : W₀ ≠ 0) (hf_tan0 : f_tan ≠ 0)
    (hP_L1 : P.ord L₁ = 0) (hP_ftan : P.ord f_tan = 0)
    (hQ'_good : ∀ (Q' : Place ℂ F), Q' ≠ Q →
      ∀ (_ : Algebra.IsIntegral (systemField (D' - WeilDivisor.ofPoint P)) F),
      placeEval hF P ⟨x ⟨0, by omega⟩, hP_S₀ ⟨0, by omega⟩⟩ ≠
        placeEval hF Q ⟨x ⟨0, by omega⟩, hQ_S₀ ⟨0, by omega⟩⟩ →
      Q'.restrict ℂ (systemField (D' - WeilDivisor.ofPoint P)) =
        Q.restrict ℂ (systemField (D' - WeilDivisor.ofPoint P)) →
      D'.coeff Q' = 0 ∧
      Q'.ord (derivativeOfSeparating hx₁ (x ⟨1, by omega⟩)) = 0 ∧
      Q'.ord (derivativeOfSeparating hx₁ (x ⟨2, by omega⟩)) = 0 ∧
      Q'.ord W₀ = 0)
    (hFP_ne : systemField (D' - WeilDivisor.ofPoint P) ≠ ⊤) : False := by
  classical
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let x₁ := x i0
  let x₂ := x i1
  let x₃ := x i2
  let Dx : Derivation ℂ F F := derivativeOfSeparating hx₁
  have hDx_x₁ : Dx x₁ = 1 := derivativeOfSeparating_self hx₁
  let x₂' : F := Dx x₂
  let x₃' : F := Dx x₃
  let b : Fin m → ℂ := fun i ↦ placeEval hF Q ⟨x i, hQ_S₀ i⟩
  let b₁ := b i0
  let b₂ := b i1
  let b₃ := b i2
  let m₂ := placeEval hF Q ⟨x₂', hQx₂'_int⟩
  let m₃ := placeEval hF Q ⟨x₃', hQx₃'_int⟩
  let FP := systemField (D' - WeilDivisor.ofPoint P)
  let aP : Fin m → ℂ := fun i ↦ placeEval hF P ⟨x i, hP_S₀ i⟩
  let a₁ := aP i0
  let a₂ := aP i1
  let a₃ := aP i2
  have ha₁_ne_b₁ : a₁ ≠ b₁ := fun hEq ↦ by
    have hne0 : x₁ - algebraMap ℂ F b₁ ≠ 0 := fun h0 ↦ by
      have hrel : algebraMap ℂ F (-b₁) + algebraMap ℂ F 1 * x₁ +
          algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x₃ = 0 := by
        simp only [map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]; linear_combination h0
      exact one_ne_zero (hlin3 _ _ _ _ hrel).2.1
    have hmem := sub_placeEval_mem_filtration_one hF P ⟨x₁, hP_S₀ i0⟩
    change x₁ - algebraMap ℂ F a₁ ∈ P.filtration 1 at hmem
    rw [hEq] at hmem
    have h1 := (P.mem_filtration_iff_le_ord hne0).mp hmem
    change P.ord (x₁ - algebraMap ℂ F b₁) = 0 at hP_x1b1
    omega
  let u : F := (x₂ - algebraMap ℂ F a₂) / (x₁ - algebraMap ℂ F a₁)
  let v : F := (x₃ - algebraMap ℂ F a₃) / (x₁ - algebraMap ℂ F a₁)
  have hu_FP : u ∈ FP := by
    dsimp only [FP]; rw [hFP_eq P hP_S₀ hDP0]; exact IntermediateField.subset_adjoin ℂ _ ⟨i1, rfl⟩
  have hv_FP : v ∈ FP := by
    dsimp only [FP]; rw [hFP_eq P hP_S₀ hDP0]; exact IntermediateField.subset_adjoin ℂ _ ⟨i2, rfl⟩
  have hden0 : x₁ - algebraMap ℂ F a₁ ≠ 0 := fun h0 ↦ by
    have hrel : algebraMap ℂ F (-a₁) + algebraMap ℂ F 1 * x₁ +
        algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x₃ = 0 := by
      simp only [map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]; linear_combination h0
    exact one_ne_zero (hlin3 _ _ _ _ hrel).2.1
  have hu_tr : Transcendental ℂ u := fun halg ↦ by
    obtain ⟨α, hα⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
    have hEq : x₂ - algebraMap ℂ F a₂ = algebraMap ℂ F α * (x₁ - algebraMap ℂ F a₁) := by
      have := congrArg (· * (x₁ - algebraMap ℂ F a₁)) hα.symm
      rwa [div_mul_cancel₀ _ hden0] at this
    have hrel : algebraMap ℂ F (α * a₁ - a₂) + algebraMap ℂ F (-α) * x₁ +
        algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x₃ = 0 := by
      simp only [map_sub, map_mul, map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
      linear_combination hEq
    exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
  have _ : FiniteDimensional FP F := finiteDimensional_of_transcendental_mem hF FP hu_FP hu_tr
  have hFP_ff : IsFunctionField ℂ FP := isFunctionField_intermediateField hF FP hu_FP hu_tr
  have _ : CharZero FP := charZero_of_injective_algebraMap (algebraMap ℂ FP).injective
  have _ : Algebra.IsSeparable FP F := inferInstance
  have hfin_ge2 : 2 ≤ Module.finrank FP F := by
    have hpos : 0 < Module.finrank FP F := Module.finrank_pos
    have hne1 : Module.finrank FP F ≠ 1 := fun h1 ↦
      hFP_ne (IntermediateField.finrank_eq_one_iff_eq_top.mp h1)
    omega
  have hDxu : Dx u * (x₁ - algebraMap ℂ F a₁) ^ 2 =
      x₂' * (x₁ - algebraMap ℂ F a₁) - (x₂ - algebraMap ℂ F a₂) := by
    have h := Dx.leibniz u (x₁ - algebraMap ℂ F a₁)
    rw [div_mul_cancel₀ _ hden0, map_sub, Dx.map_algebraMap, sub_zero, map_sub,
      Dx.map_algebraMap, sub_zero, hDx_x₁, smul_eq_mul, smul_eq_mul] at h
    have h1 : x₂' = Dx u * (x₁ - algebraMap ℂ F a₁) + u := by
      change x₂' = _ at h; linear_combination h
    have h2 : Dx u * (x₁ - algebraMap ℂ F a₁) = x₂' - u := eq_sub_of_add_eq h1.symm
    have h3 : (Dx u * (x₁ - algebraMap ℂ F a₁)) * (x₁ - algebraMap ℂ F a₁) =
        (x₂' - u) * (x₁ - algebraMap ℂ F a₁) := congrArg (· * (x₁ - algebraMap ℂ F a₁)) h2
    rw [sub_mul, div_mul_cancel₀ _ hden0] at h3
    linear_combination h3
  have hDxv : Dx v * (x₁ - algebraMap ℂ F a₁) ^ 2 =
      x₃' * (x₁ - algebraMap ℂ F a₁) - (x₃ - algebraMap ℂ F a₃) := by
    have h := Dx.leibniz v (x₁ - algebraMap ℂ F a₁)
    rw [div_mul_cancel₀ _ hden0, map_sub, Dx.map_algebraMap, sub_zero, map_sub,
      Dx.map_algebraMap, sub_zero, hDx_x₁, smul_eq_mul, smul_eq_mul] at h
    have h1 : x₃' = Dx v * (x₁ - algebraMap ℂ F a₁) + v := by
      change x₃' = _ at h; linear_combination h
    have h2 : Dx v * (x₁ - algebraMap ℂ F a₁) = x₃' - v := eq_sub_of_add_eq h1.symm
    have h3 : (Dx v * (x₁ - algebraMap ℂ F a₁)) * (x₁ - algebraMap ℂ F a₁) =
        (x₃' - v) * (x₁ - algebraMap ℂ F a₁) := congrArg (· * (x₁ - algebraMap ℂ F a₁)) h2
    rw [sub_mul, div_mul_cancel₀ _ hden0] at h3
    linear_combination h3
  have hdenQ_ord : Q.ord (x₁ - algebraMap ℂ F a₁) = 0 := by
    have hnn : 0 ≤ Q.ord (x₁ - algebraMap ℂ F a₁) := Q.mem_integers_iff_ord_nonneg.mp
      (sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers a₁))
    have hnot : ¬ (0 < Q.ord (x₁ - algebraMap ℂ F a₁)) := fun hpos ↦ ha₁_ne_b₁ <| by
      have hev := (placeEval_eq_zero_iff_ord_pos hF Q
        (z := ⟨x₁ - algebraMap ℂ F a₁,
          sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers a₁)⟩) hden0).mpr hpos
      have hmk : (⟨x₁ - algebraMap ℂ F a₁,
          sub_mem (hQ_S₀ i0) (Q.algebraMap_mem_integers a₁)⟩ : Q.integers) =
          ⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁ := Subtype.ext rfl
      rw [hmk, map_sub, placeEval_algebraMap, sub_eq_zero] at hev
      exact hev.symm
    omega
  have huQ_int : u ∈ Q.integers := by
    rcases eq_or_ne (x₂ - algebraMap ℂ F a₂) 0 with h0 | h0
    · simp [u, h0, zero_mem]
    · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hden0, hdenQ_ord, sub_zero]
      exact Q.mem_integers_iff_ord_nonneg.mp (sub_mem (hQ_S₀ i1) (Q.algebraMap_mem_integers _))
  have hvQ_int : v ∈ Q.integers := by
    rcases eq_or_ne (x₃ - algebraMap ℂ F a₃) 0 with h0 | h0
    · simp [v, h0, zero_mem]
    · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hden0, hdenQ_ord, sub_zero]
      exact Q.mem_integers_iff_ord_nonneg.mp (sub_mem (hQ_S₀ i2) (Q.algebraMap_mem_integers _))
  have hL₁P_int : L₁ ∈ P.integers := by
    rw [hL₁_def]
    exact sub_mem (sub_mem (hP_S₀ i1) (P.algebraMap_mem_integers _))
      (mul_mem (P.algebraMap_mem_integers _) (sub_mem (hP_S₀ i0) (P.algebraMap_mem_integers _)))
  have hL₂P_int : L₂ ∈ P.integers := by
    rw [hL₂_def]
    exact sub_mem (sub_mem (hP_S₀ i2) (P.algebraMap_mem_integers _))
      (mul_mem (P.algebraMap_mem_integers _) (sub_mem (hP_S₀ i0) (P.algebraMap_mem_integers _)))
  have hL₁P_val : placeEval hF P ⟨L₁, hL₁P_int⟩ = (a₂ - b₂) - m₂ * (a₁ - b₁) := by
    have hmk : (⟨L₁, hL₁P_int⟩ : P.integers) =
        (⟨x₂, hP_S₀ i1⟩ - algebraMap ℂ P.integers b₂) -
          algebraMap ℂ P.integers m₂ * (⟨x₁, hP_S₀ i0⟩ - algebraMap ℂ P.integers b₁) :=
      Subtype.ext hL₁_def
    rw [hmk, map_sub, map_sub, map_mul, map_sub, placeEval_algebraMap,
      placeEval_algebraMap, placeEval_algebraMap]
  have hL₂P_val : placeEval hF P ⟨L₂, hL₂P_int⟩ = (a₃ - b₃) - m₃ * (a₁ - b₁) := by
    have hmk : (⟨L₂, hL₂P_int⟩ : P.integers) =
        (⟨x₃, hP_S₀ i2⟩ - algebraMap ℂ P.integers b₃) -
          algebraMap ℂ P.integers m₃ * (⟨x₁, hP_S₀ i0⟩ - algebraMap ℂ P.integers b₁) :=
      Subtype.ext hL₂_def
    rw [hmk, map_sub, map_sub, map_mul, map_sub, placeEval_algebraMap,
      placeEval_algebraMap, placeEval_algebraMap]
  have hL₁P_ne0 : placeEval hF P ⟨L₁, hL₁P_int⟩ ≠ 0 := fun h0 ↦ by
    have hpos := (placeEval_eq_zero_iff_ord_pos hF P (z := ⟨L₁, hL₁P_int⟩) hL₁0).mp h0
    dsimp only at hpos; omega
  let tQ : F := x₁ - algebraMap ℂ F b₁
  have htQ_tr : Transcendental ℂ tQ := fun halg ↦ hx₁ <| by
    have h1 : x₁ = tQ + algebraMap ℂ F b₁ := by simp [tQ]
    change IsAlgebraic ℂ x₁
    rw [h1]; exact halg.add (isAlgebraic_algebraMap b₁)
  have _ : FiniteDimensional ℂ⟮tQ⟯ F := hF.finiteDimensional_adjoin htQ_tr
  have _ : CharZero ℂ⟮tQ⟯ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⟮tQ⟯).injective
  have _ : Algebra.IsSeparable ℂ⟮tQ⟯ F := inferInstance
  have _ := Q.finiteDimensional_residueField hF
  have htQ_ord : Q.ord tQ = 1 :=
    ord_sub_placeEval_eq_one_of_ramificationIdx_eq_one hF hx₁ (hQ_S₀ i0) hQram
  have hDx_eq_tQ : ∀ y : F, derivativeOfSeparating htQ_tr y = Dx y :=
    derivativeOfSeparating_sub_algebraMap hx₁ htQ_tr
  have hDxuQ_int : Dx u ∈ Q.integers := by
    rw [← hDx_eq_tQ]; exact Q.derivativeOfSeparating_mem_integers htQ_ord htQ_tr huQ_int
  have hDxvQ_int : Dx v ∈ Q.integers := by
    rw [← hDx_eq_tQ]; exact Q.derivativeOfSeparating_mem_integers htQ_ord htQ_tr hvQ_int
  have hDxuQ_ev : placeEval hF Q ⟨Dx u, hDxuQ_int⟩ * (b₁ - a₁) ^ 2 =
      placeEval hF P ⟨L₁, hL₁P_int⟩ := by
    have h1 : (⟨Dx u, hDxuQ_int⟩ : Q.integers) *
        (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁) ^ 2 =
        ⟨x₂', hQx₂'_int⟩ * (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁) -
          (⟨x₂, hQ_S₀ i1⟩ - algebraMap ℂ Q.integers a₂) := Subtype.ext hDxu
    have h2 := congrArg (placeEval hF Q) h1
    simp only [map_mul, map_sub, map_pow, placeEval_algebraMap] at h2
    rw [hL₁P_val]
    change placeEval hF Q ⟨Dx u, hDxuQ_int⟩ * (b₁ - a₁) ^ 2 = _
    linear_combination h2
  have hDxvQ_ev : placeEval hF Q ⟨Dx v, hDxvQ_int⟩ * (b₁ - a₁) ^ 2 =
      placeEval hF P ⟨L₂, hL₂P_int⟩ := by
    have h1 : (⟨Dx v, hDxvQ_int⟩ : Q.integers) *
        (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁) ^ 2 =
        ⟨x₃', hQx₃'_int⟩ * (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁) -
          (⟨x₃, hQ_S₀ i2⟩ - algebraMap ℂ Q.integers a₃) := Subtype.ext hDxv
    have h2 := congrArg (placeEval hF Q) h1
    simp only [map_mul, map_sub, map_pow, placeEval_algebraMap] at h2
    rw [hL₂P_val]
    change placeEval hF Q ⟨Dx v, hDxvQ_int⟩ * (b₁ - a₁) ^ 2 = _
    linear_combination h2
  have hDxuQ_ne0 : placeEval hF Q ⟨Dx u, hDxuQ_int⟩ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hDxuQ_ev; exact hL₁P_ne0 hDxuQ_ev.symm
  have hDxu0 : Dx u ≠ 0 := fun h0 ↦ hDxuQ_ne0 <| by
    have hsub : (⟨Dx u, hDxuQ_int⟩ : Q.integers) = 0 := Subtype.ext h0
    rw [hsub, map_zero]
  set uQ := placeEval hF Q ⟨u, huQ_int⟩
  have huQ_ord1 : Q.ord (u - algebraMap ℂ F uQ) = 1 := by
    have huQ_ne0 : u - algebraMap ℂ F uQ ≠ 0 := fun h0 ↦
      hu_tr (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap uQ)
    have hge1 : 1 ≤ Q.ord (u - algebraMap ℂ F uQ) :=
      (Q.mem_filtration_iff_le_ord huQ_ne0).mp (sub_placeEval_mem_filtration_one hF Q ⟨u, huQ_int⟩)
    by_contra hne1
    have hmem2 : u - algebraMap ℂ F uQ ∈ Q.filtration 2 :=
      (Q.mem_filtration_iff_le_ord huQ_ne0).mpr (by omega)
    have hder := Q.derivativeOfSeparating_mem_filtration htQ_ord htQ_tr hmem2
    rw [hDx_eq_tQ, map_sub, Derivation.map_algebraMap, sub_zero] at hder
    have hpos : 0 < Q.ord (Dx u) := by
      have := (Q.mem_filtration_iff_le_ord hDxu0).mp hder; omega
    exact hDxuQ_ne0 ((placeEval_eq_zero_iff_ord_pos hF Q hDxu0).mpr hpos)
  have hQram_FP : Place.ramificationIdx FP Q = 1 := by
    let zFP : FP := ⟨u - algebraMap ℂ F uQ, sub_mem hu_FP (IntermediateField.algebraMap_mem FP uQ)⟩
    have hord := Place.ord_algebraMap_restrict (k := ℂ) (F := FP) (P' := Q) zFP
    change Q.ord (u - algebraMap ℂ F uQ) = _ at hord
    rw [huQ_ord1] at hord
    have he_pos : 0 < Place.ramificationIdx FP Q := Place.ramificationIdx_pos FP Q
    have h1 : (Place.ramificationIdx FP Q : ℤ) ∣ 1 := ⟨_, hord⟩
    have hle : (Place.ramificationIdx FP Q : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
    omega
  have hQrel_FP : Place.relativeDegree ℂ FP Q = 1 := by
    have h := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict ℂ FP Q
    rw [Module.finrank_self, one_mul,
      Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
      (Q.restrict ℂ FP).degree_eq_one_of_isAlgClosed_of_isFunctionField hFP_ff] at h
    omega
  obtain ⟨Q', hQ'neQ, hQ'res⟩ : ∃ Q' : Place ℂ F, Q' ≠ Q ∧ Q'.restrict ℂ FP = Q.restrict ℂ FP := by
    let fib := (Place.finite_setOf_restrict_eq (k' := ℂ) (F' := F) ℂ FP (Q.restrict ℂ FP)).toFinset
    have hsum := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable ℂ FP
      (Q.restrict ℂ FP) (s := fib) (fun _ ↦ Set.Finite.mem_toFinset _)
    by_contra hall; push Not at hall
    have hfib_eq : fib = {Q} := by
      ext R
      simp only [fib, Set.Finite.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun hR ↦ by by_contra hne; exact hall R hne hR, fun h ↦ h ▸ rfl⟩
    rw [hfib_eq, Finset.sum_singleton, hQram_FP, hQrel_FP] at hsum
    omega
  obtain ⟨hDQ'0, hQ'x₂'0, hQ'x₃'0, hQ'W₀0⟩ := hQ'_good Q' hQ'neQ inferInstance ha₁_ne_b₁ hQ'res
  have hQ'_S₀ : ∀ i, x i ∈ Q'.integers := fun i ↦ by
    rcases eq_or_ne (x i) 0 with h0 | h0
    · rw [h0]; exact zero_mem _
    · have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (hx_mem i) Q'
      rw [hDQ'0, neg_zero] at h
      exact Q'.mem_integers_iff_ord_nonneg.mpr h
  have hQ'x₂'_int : x₂' ∈ Q'.integers := Q'.mem_integers_iff_ord_nonneg.mpr hQ'x₂'0.ge
  have hQ'x₃'_int : x₃' ∈ Q'.integers := Q'.mem_integers_iff_ord_nonneg.mpr hQ'x₃'0.ge
  have hQ'neP : Q' ≠ P := fun hEq ↦ by
    have hresP : P.restrict ℂ FP = Q.restrict ℂ FP := hEq ▸ hQ'res
    let tP : F := x₁ - algebraMap ℂ F a₁
    have htP_tr : Transcendental ℂ tP := fun halg ↦ hx₁ <| by
      have h1 : x₁ = tP + algebraMap ℂ F a₁ := by simp [tP]
      change IsAlgebraic ℂ x₁
      rw [h1]; exact halg.add (isAlgebraic_algebraMap a₁)
    have _ : FiniteDimensional ℂ⟮tP⟯ F := hF.finiteDimensional_adjoin htP_tr
    have _ : CharZero ℂ⟮tP⟯ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⟮tP⟯).injective
    have _ : Algebra.IsSeparable ℂ⟮tP⟯ F := inferInstance
    have _ := P.finiteDimensional_residueField hF
    have htP_ord : P.ord tP = 1 :=
      ord_sub_placeEval_eq_one_of_ramificationIdx_eq_one hF hx₁ (hP_S₀ i0) hPram
    have hlead := P.derivativeOfSeparating_sub_zsmul_mem_filtration htP_ord htP_tr
      (sub_placeEval_mem_filtration_one hF P ⟨x₂, hP_S₀ i1⟩)
    have hDx_tP : derivativeOfSeparating htP_tr (x₂ - algebraMap ℂ F a₂) = x₂' := by
      rw [derivativeOfSeparating_sub_algebraMap hx₁ htP_tr, map_sub, Derivation.map_algebraMap,
        sub_zero]
    rw [hDx_tP, one_zsmul] at hlead
    have htu : tP⁻¹ * (x₂ - algebraMap ℂ F a₂) = u := by dsimp only [u, tP]; ring
    rw [htu] at hlead
    obtain ⟨huP_int, hev_u⟩ := placeEval_eq_of_restrict_eq hF hresP.symm (z := ⟨u, hu_FP⟩) huQ_int
    have hPx₂'_int : x₂' ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hPx₂'0.ge
    have huP_eq_x₂' : placeEval hF P ⟨u, huP_int⟩ = placeEval hF P ⟨x₂', hPx₂'_int⟩ := by
      have hsub_ev : placeEval hF P ⟨x₂' - u, sub_mem hPx₂'_int huP_int⟩ = 0 := by
        rcases eq_or_ne (x₂' - u) 0 with h0 | h0
        · have hsub : (⟨x₂' - u, sub_mem hPx₂'_int huP_int⟩ : P.integers) = 0 := Subtype.ext h0
          rw [hsub, map_zero]
        · refine (placeEval_eq_zero_iff_ord_pos hF P h0).mpr ?_
          have hord := (P.mem_filtration_iff_le_ord h0).mp hlead
          change 0 < P.ord (x₂' - u); omega
      have hmk : (⟨x₂' - u, sub_mem hPx₂'_int huP_int⟩ : P.integers) =
          ⟨x₂', hPx₂'_int⟩ - ⟨u, huP_int⟩ := Subtype.ext rfl
      rw [hmk, map_sub, sub_eq_zero] at hsub_ev
      exact hsub_ev.symm
    have hmulQ : uQ * (b₁ - a₁) = b₂ - a₂ := by
      have h1 : (⟨u, huQ_int⟩ : Q.integers) * (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁) =
          ⟨x₂, hQ_S₀ i1⟩ - algebraMap ℂ Q.integers a₂ := Subtype.ext (div_mul_cancel₀ _ hden0)
      simpa [map_mul, map_sub, placeEval_algebraMap, uQ, b, b₁, b₂] using
        congrArg (placeEval hF Q) h1
    have hftan_int : f_tan ∈ P.integers := by
      rw [hf_tan_def]
      exact sub_mem (mul_mem hPx₂'_int (sub_mem (P.algebraMap_mem_integers _) (hP_S₀ i0)))
        (sub_mem (P.algebraMap_mem_integers _) (hP_S₀ i1))
    have hftan_ev : placeEval hF P ⟨f_tan, hftan_int⟩ = 0 := by
      have hmk : (⟨f_tan, hftan_int⟩ : P.integers) =
          ⟨x₂', hPx₂'_int⟩ * (algebraMap ℂ P.integers b₁ - ⟨x₁, hP_S₀ i0⟩) -
            (algebraMap ℂ P.integers b₂ - ⟨x₂, hP_S₀ i1⟩) := Subtype.ext hf_tan_def
      rw [hmk, map_sub, map_mul, map_sub, map_sub, placeEval_algebraMap, placeEval_algebraMap]
      change placeEval hF P ⟨x₂', hPx₂'_int⟩ * (b₁ - a₁) - (b₂ - a₂) = 0
      rw [← huP_eq_x₂', ← hev_u, hmulQ, sub_self]
    have hpos := (placeEval_eq_zero_iff_ord_pos hF P hf_tan0).mp hftan_ev
    dsimp only at hpos; omega
  let c₁ := placeEval hF Q' ⟨x₁, hQ'_S₀ i0⟩
  let c₂ := placeEval hF Q' ⟨x₂, hQ'_S₀ i1⟩
  let c₃ := placeEval hF Q' ⟨x₃, hQ'_S₀ i2⟩
  have hc₁_ne_a₁ : c₁ ≠ a₁ := fun hEq ↦ by
    apply hQ'neP
    refine (eq_of_placeEval_eq_of_conductor hF (by omega) hx₁ hcA hc0 hcond
      hP_S₀ hQ'_S₀ hPc0 fun i ↦ ?_).symm
    let ui : F := (x i - algebraMap ℂ F (aP i)) / (x₁ - algebraMap ℂ F a₁)
    have hui_FP : ui ∈ FP := by
      dsimp only [FP]; rw [hFP_eq P hP_S₀ hDP0]
      exact IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩
    have huiQ_int : ui ∈ Q.integers := by
      rcases eq_or_ne (x i - algebraMap ℂ F (aP i)) 0 with h0 | h0
      · simp [ui, h0, zero_mem]
      · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hden0, hdenQ_ord, sub_zero]
        exact Q.mem_integers_iff_ord_nonneg.mp (sub_mem (hQ_S₀ i) (Q.algebraMap_mem_integers _))
    have huiQ'_int : ui ∈ Q'.integers :=
      (placeEval_eq_of_restrict_eq hF hQ'res.symm (z := ⟨ui, hui_FP⟩) huiQ_int).1
    have hmul : (⟨ui, huiQ'_int⟩ : Q'.integers) *
        (⟨x₁, hQ'_S₀ i0⟩ - algebraMap ℂ Q'.integers a₁) =
        ⟨x i, hQ'_S₀ i⟩ - algebraMap ℂ Q'.integers (aP i) := Subtype.ext (div_mul_cancel₀ _ hden0)
    have h2 := congrArg (placeEval hF Q') hmul
    simp only [map_mul, map_sub, placeEval_algebraMap] at h2
    change placeEval hF Q' ⟨ui, huiQ'_int⟩ * (c₁ - a₁) =
      placeEval hF Q' ⟨x i, hQ'_S₀ i⟩ - aP i at h2
    rw [hEq, sub_self, mul_zero] at h2
    exact sub_eq_zero.mp h2.symm
  obtain ⟨huQ'_int, hev_u⟩ := placeEval_eq_of_restrict_eq hF hQ'res.symm (z := ⟨u, hu_FP⟩) huQ_int
  obtain ⟨hvQ'_int, hev_v⟩ := placeEval_eq_of_restrict_eq hF hQ'res.symm (z := ⟨v, hv_FP⟩) hvQ_int
  have hmul_uQ : uQ * (b₁ - a₁) = b₂ - a₂ := by
    have h1 : (⟨u, huQ_int⟩ : Q.integers) * (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁) =
        ⟨x₂, hQ_S₀ i1⟩ - algebraMap ℂ Q.integers a₂ := Subtype.ext (div_mul_cancel₀ _ hden0)
    simpa [map_mul, map_sub, placeEval_algebraMap, uQ, b, b₁, b₂] using congrArg (placeEval hF Q) h1
  have hmul_vQ : placeEval hF Q ⟨v, hvQ_int⟩ * (b₁ - a₁) = b₃ - a₃ := by
    have h1 : (⟨v, hvQ_int⟩ : Q.integers) * (⟨x₁, hQ_S₀ i0⟩ - algebraMap ℂ Q.integers a₁) =
        ⟨x₃, hQ_S₀ i2⟩ - algebraMap ℂ Q.integers a₃ := Subtype.ext (div_mul_cancel₀ _ hden0)
    simpa [map_mul, map_sub, placeEval_algebraMap, b, b₁, b₃] using congrArg (placeEval hF Q) h1
  have hmul_uQ' : uQ * (c₁ - a₁) = c₂ - a₂ := by
    have h1 : (⟨u, huQ'_int⟩ : Q'.integers) * (⟨x₁, hQ'_S₀ i0⟩ - algebraMap ℂ Q'.integers a₁) =
        ⟨x₂, hQ'_S₀ i1⟩ - algebraMap ℂ Q'.integers a₂ := Subtype.ext (div_mul_cancel₀ _ hden0)
    simpa [map_mul, map_sub, placeEval_algebraMap, ← hev_u, uQ, c₁, c₂] using
      congrArg (placeEval hF Q') h1
  have hmul_vQ' : placeEval hF Q ⟨v, hvQ_int⟩ * (c₁ - a₁) = c₃ - a₃ := by
    have h1 : (⟨v, hvQ'_int⟩ : Q'.integers) * (⟨x₁, hQ'_S₀ i0⟩ - algebraMap ℂ Q'.integers a₁) =
        ⟨x₃, hQ'_S₀ i2⟩ - algebraMap ℂ Q'.integers a₃ := Subtype.ext (div_mul_cancel₀ _ hden0)
    simpa [map_mul, map_sub, placeEval_algebraMap, ← hev_v, c₁, c₃] using
      congrArg (placeEval hF Q') h1
  let uFP : FP := ⟨u, hu_FP⟩
  let vFP : FP := ⟨v, hv_FP⟩
  have huFP_tr : Transcendental ℂ uFP := fun ⟨p, hp0, hp⟩ ↦
    hu_tr ⟨p, hp0, by
      have h := congrArg (IsScalarTower.toAlgHom ℂ FP F) hp
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h
      exact h⟩
  have _ : FiniteDimensional ℂ⟮uFP⟯ FP := hFP_ff.finiteDimensional_adjoin huFP_tr
  have _ : CharZero ℂ⟮uFP⟯ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⟮uFP⟯).injective
  have _ : Algebra.IsSeparable ℂ⟮uFP⟯ FP := inferInstance
  have _ : FiniteDimensional ℂ⟮u⟯ F := hF.finiteDimensional_adjoin hu_tr
  have _ : CharZero ℂ⟮u⟯ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⟮u⟯).injective
  have _ : Algebra.IsSeparable ℂ⟮u⟯ F := inferInstance
  have _ : FiniteDimensional ℂ⟮algebraMap FP F uFP⟯ F := ‹FiniteDimensional ℂ⟮u⟯ F›
  have _ : Algebra.IsSeparable ℂ⟮algebraMap FP F uFP⟯ F := ‹Algebra.IsSeparable ℂ⟮u⟯ F›
  let wFP : FP := derivativeOfSeparating huFP_tr vFP
  have hw_eq : Dx v = (wFP : F) * Dx u := by
    have hchain := Dx.apply_eq_derivativeOfSeparating_smul hu_tr v
    have hext : derivativeOfSeparating hu_tr (algebraMap FP F vFP) =
        algebraMap FP F (derivativeOfSeparating huFP_tr vFP) :=
      derivativeOfSeparating_algebraMap (k := ℂ) (k' := ℂ) (F := FP) (F' := F)
        huFP_tr hu_tr vFP
    have hv_eq : algebraMap FP F vFP = v := rfl
    rw [hv_eq] at hext
    rw [hext, smul_eq_mul] at hchain
    exact hchain
  have hDxuQ_ord0 : Q.ord (Dx u) = 0 := by
    have hnn := Q.mem_integers_iff_ord_nonneg.mp hDxuQ_int
    have hnot : ¬ (0 < Q.ord (Dx u)) := fun hpos ↦
      hDxuQ_ne0 ((placeEval_eq_zero_iff_ord_pos hF Q hDxu0).mpr hpos)
    omega
  have hwQ_int : (wFP : F) ∈ Q.integers := by
    have hdiv : (wFP : F) = Dx v / Dx u := eq_div_of_mul_eq hDxu0 hw_eq.symm
    rw [hdiv]
    rcases eq_or_ne (Dx v) 0 with h0 | h0
    · simp [h0, zero_mem]
    · rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div h0 hDxu0, hDxuQ_ord0, sub_zero]
      exact Q.mem_integers_iff_ord_nonneg.mp hDxvQ_int
  obtain ⟨hwQ'_int, hev_w⟩ := placeEval_eq_of_restrict_eq hF hQ'res.symm (z := wFP) hwQ_int
  have hwQ_mul : placeEval hF Q ⟨(wFP : F), hwQ_int⟩ * placeEval hF P ⟨L₁, hL₁P_int⟩ =
      placeEval hF P ⟨L₂, hL₂P_int⟩ := by
    have h1 : (⟨Dx v, hDxvQ_int⟩ : Q.integers) =
        ⟨(wFP : F), hwQ_int⟩ * ⟨Dx u, hDxuQ_int⟩ := Subtype.ext hw_eq
    have h2 : placeEval hF Q ⟨Dx v, hDxvQ_int⟩ =
        placeEval hF Q ⟨(wFP : F), hwQ_int⟩ * placeEval hF Q ⟨Dx u, hDxuQ_int⟩ := by
      have := congrArg (placeEval hF Q) h1
      rwa [map_mul] at this
    have h3 : placeEval hF Q ⟨Dx v, hDxvQ_int⟩ * (b₁ - a₁) ^ 2 =
        placeEval hF Q ⟨(wFP : F), hwQ_int⟩ *
          (placeEval hF Q ⟨Dx u, hDxuQ_int⟩ * (b₁ - a₁) ^ 2) := by rw [h2]; ring
    rw [hDxvQ_ev, hDxuQ_ev] at h3
    exact h3.symm
  have hrelQ' : placeEval hF Q' ⟨x₃', hQ'x₃'_int⟩ * (c₁ - a₁) - (c₃ - a₃) =
      placeEval hF Q' ⟨(wFP : F), hwQ'_int⟩ *
        (placeEval hF Q' ⟨x₂', hQ'x₂'_int⟩ * (c₁ - a₁) - (c₂ - a₂)) := by
    have hEqF : x₃' * (x₁ - algebraMap ℂ F a₁) - (x₃ - algebraMap ℂ F a₃) =
        (wFP : F) * (x₂' * (x₁ - algebraMap ℂ F a₁) - (x₂ - algebraMap ℂ F a₂)) := by
      rw [← hDxv, ← hDxu, hw_eq]; ring
    have h1 : ⟨x₃', hQ'x₃'_int⟩ * (⟨x₁, hQ'_S₀ i0⟩ - algebraMap ℂ Q'.integers a₁) -
        (⟨x₃, hQ'_S₀ i2⟩ - algebraMap ℂ Q'.integers a₃) =
        ⟨(wFP : F), hwQ'_int⟩ * (⟨x₂', hQ'x₂'_int⟩ *
          (⟨x₁, hQ'_S₀ i0⟩ - algebraMap ℂ Q'.integers a₁) -
          (⟨x₂, hQ'_S₀ i1⟩ - algebraMap ℂ Q'.integers a₂)) := Subtype.ext hEqF
    simpa [map_sub, map_mul, placeEval_algebraMap, c₁, c₂, c₃] using congrArg (placeEval hF Q') h1
  have hW₀Q'_int : W₀ ∈ Q'.integers := by
    have hA := Q'.algebraMap_mem_integers
    have hL₁_int : L₁ ∈ Q'.integers := by
      rw [hL₁_def]
      exact sub_mem (sub_mem (hQ'_S₀ i1) (hA _)) (mul_mem (hA _) (sub_mem (hQ'_S₀ i0) (hA _)))
    have hL₂_int : L₂ ∈ Q'.integers := by
      rw [hL₂_def]
      exact sub_mem (sub_mem (hQ'_S₀ i2) (hA _)) (mul_mem (hA _) (sub_mem (hQ'_S₀ i0) (hA _)))
    have hD1_int : Dx L₁ ∈ Q'.integers := by
      rw [show Dx L₁ = _ from hDxL₁]; exact sub_mem hQ'x₂'_int (hA _)
    have hD2_int : Dx L₂ ∈ Q'.integers := by
      rw [show Dx L₂ = _ from hDxL₂]; exact sub_mem hQ'x₃'_int (hA _)
    rw [hW₀_def]; exact sub_mem (mul_mem hD2_int hL₁_int) (mul_mem hL₂_int hD1_int)
  have hW₀Q'_ev : placeEval hF Q' ⟨W₀, hW₀Q'_int⟩ =
      (placeEval hF Q' ⟨x₃', hQ'x₃'_int⟩ - m₃) * ((c₂ - b₂) - m₂ * (c₁ - b₁)) -
        ((c₃ - b₃) - m₃ * (c₁ - b₁)) * (placeEval hF Q' ⟨x₂', hQ'x₂'_int⟩ - m₂) := by
    have hmk : (⟨W₀, hW₀Q'_int⟩ : Q'.integers) =
        (⟨x₃', hQ'x₃'_int⟩ - algebraMap ℂ Q'.integers m₃) *
          ((⟨x₂, hQ'_S₀ i1⟩ - algebraMap ℂ Q'.integers b₂) -
            algebraMap ℂ Q'.integers m₂ * (⟨x₁, hQ'_S₀ i0⟩ - algebraMap ℂ Q'.integers b₁)) -
        ((⟨x₃, hQ'_S₀ i2⟩ - algebraMap ℂ Q'.integers b₃) -
            algebraMap ℂ Q'.integers m₃ * (⟨x₁, hQ'_S₀ i0⟩ - algebraMap ℂ Q'.integers b₁)) *
          (⟨x₂', hQ'x₂'_int⟩ - algebraMap ℂ Q'.integers m₂) := Subtype.ext <| by
      change W₀ = _
      rw [hW₀_def, hDxL₁, hDxL₂, hL₁_def, hL₂_def]; rfl
    rw [hmk]
    simp only [map_sub, map_mul, placeEval_algebraMap]
    rfl
  have hW₀Q'_zero : placeEval hF Q' ⟨W₀, hW₀Q'_int⟩ = 0 := by
    set L1P := placeEval hF P ⟨L₁, hL₁P_int⟩
    set L2P := placeEval hF P ⟨L₂, hL₂P_int⟩
    set wQ := placeEval hF Q ⟨(wFP : F), hwQ_int⟩
    set y2 := placeEval hF Q' ⟨x₂', hQ'x₂'_int⟩
    set y3 := placeEval hF Q' ⟨x₃', hQ'x₃'_int⟩
    set vQ := placeEval hF Q ⟨v, hvQ_int⟩
    have hba0 : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁_ne_b₁.symm
    have hca0 : c₁ - a₁ ≠ 0 := sub_ne_zero.mpr hc₁_ne_a₁
    have hL1P_fac : L1P = (b₁ - a₁) * (m₂ - uQ) := by linear_combination hL₁P_val + hmul_uQ
    have hL2P_fac : L2P = (b₁ - a₁) * (m₃ - vQ) := by linear_combination hL₂P_val + hmul_vQ
    have hwm : wQ * (m₂ - uQ) = m₃ - vQ :=
      mul_left_cancel₀ hba0 (by linear_combination hwQ_mul - wQ * hL1P_fac + hL2P_fac)
    have hwy : y3 - vQ = wQ * (y2 - uQ) := by
      rw [← hev_w] at hrelQ'
      exact mul_left_cancel₀ hca0 (by linear_combination hrelQ' - hmul_vQ' + wQ * hmul_uQ')
    have hcb2 : c₂ - b₂ = uQ * (c₁ - b₁) := by linear_combination hmul_uQ - hmul_uQ'
    have hcb3 : c₃ - b₃ = vQ * (c₁ - b₁) := by linear_combination hmul_vQ - hmul_vQ'
    have hy3_eq : y3 - m₃ = wQ * (y2 - m₂) := by linear_combination hwy + hwm
    have hvm3 : vQ - m₃ = wQ * (uQ - m₂) := by linear_combination hwm
    rw [hW₀Q'_ev, hcb2, hcb3, hy3_eq]
    linear_combination -(c₁ - b₁) * (y2 - m₂) * hvm3
  have hpos := (placeEval_eq_zero_iff_ord_pos hF Q' hW₀0).mp hW₀Q'_zero
  dsimp only at hpos; omega

/-- **Birational projection from a general point**: if `|D|` is base-point-free, birational
(`systemField D = ⊤`), and has `dim D ≥ 4`, then outside any finite set `B` there is a place `P`
such that `|D - P|` is still base-point-free and birational. -/
lemma exists_birational_projection (hF : IsFunctionField ℂ F) {D : Divisor ℂ F}
    (hbpf : IsDivisorBPF D) (hdim : 4 ≤ Divisor.dim D) (hbir : systemField D = ⊤)
    {B : Set (Place ℂ F)} (hB : B.Finite) :
    ∃ P : Place ℂ F, P ∉ B ∧
      IsDivisorBPF (D - WeilDivisor.ofPoint P) ∧
      systemField (D - WeilDivisor.ofPoint P) = ⊤ := by
  classical
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  have _ := finiteDimensional_riemannRochSpace hF D
  -- Translate `D` to effective `D'` with `1 ∈ L(D')`.
  obtain ⟨s₀, hs₀, hs₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
  let u₀ : Fˣ := Units.mk0 s₀ hs₀0
  let D' : Divisor ℂ F := D + Divisor.principal hF u₀
  have hD'_eff : 0 ≤ D' := by
    have := (mem_riemannRochSpace_units_iff hF (z := u₀)).mp hs₀
    simpa [D', add_comm] using this
  have hD'_bpf : IsDivisorBPF D' := (isDivisorBPF_add_principal hF D u₀).mpr hbpf
  have hD'_bir : systemField D' = ⊤ := by rwa [systemField_add_principal]
  have hD'_dim : Divisor.dim D' = Divisor.dim D := by
    have h := Divisor.dim_sub_principal hF u₀⁻¹ D
    rwa [Divisor.principal_inv, sub_neg_eq_add] at h
  have h1_mem : (1 : F) ∈ riemannRochSpace D' := one_mem_riemannRochSpace_iff.mpr hD'_eff
  have _ := finiteDimensional_riemannRochSpace hF D'
  -- Decompose `L(D') = ℂ·1 ⊕ U` and pick a basis `x : Fin m → F` of `U` (`m = dim D' - 1 ≥ 3`).
  let oneV : riemannRochSpace D' := ⟨1, h1_mem⟩
  let W1 : Submodule ℂ (riemannRochSpace D') := Submodule.span ℂ ({oneV} : Set _)
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W1
  have hW1_dim : Module.finrank ℂ W1 = 1 :=
    finrank_span_singleton (fun h0 ↦ one_ne_zero (congrArg Subtype.val h0))
  have hU_dim : Module.finrank ℂ U = Divisor.dim D' - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hWU
    rw [hW1_dim, ← Divisor.dim_def] at hadd
    omega
  let m := Divisor.dim D' - 1
  have hm3 : 3 ≤ m := by omega
  let bU : Module.Basis (Fin m) ℂ U := Module.finBasisOfFinrankEq ℂ U hU_dim
  let x : Fin m → F := fun i ↦ ((bU i : riemannRochSpace D') : F)
  have hx_mem : ∀ i, x i ∈ riemannRochSpace D' := fun i ↦ (bU i : riemannRochSpace D').2
  -- Linear independence of `1` together with `x 0, ..., x (m-1)`.
  have hlin : ∀ (α : ℂ) (v : Fin m → ℂ),
      algebraMap ℂ F α + ∑ i, v i • x i = 0 → α = 0 ∧ ∀ i, v i = 0 := by
    intro α v hsum
    let w : riemannRochSpace D' := α • oneV
    let u : riemannRochSpace D' := ∑ i, v i • (bU i : riemannRochSpace D')
    have hwW : w ∈ W1 := Submodule.smul_mem W1 α (Submodule.subset_span rfl)
    have huU : u ∈ U := Submodule.sum_mem U fun i _ ↦ Submodule.smul_mem U (v i) (bU i).2
    have hwu0 : w + u = 0 := Subtype.ext <| by
      simpa [w, u, oneV, x, Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def] using hsum
    have hw_neg : w = -u := eq_neg_of_add_eq_zero_left hwu0
    have hwU : w ∈ U := hw_neg ▸ U.neg_mem huU
    have hw0 : w = 0 := hWU.inf_eq_bot.le ⟨hwW, hwU⟩
    have hα0 : α = 0 := by
      have h1 : algebraMap ℂ F α = 0 := by
        simpa [w, oneV, Algebra.smul_def] using congrArg Subtype.val hw0
      exact (algebraMap ℂ F).injective (h1.trans (map_zero _).symm)
    have hu0 : u = 0 := by rw [hw0, zero_add] at hwu0; exact hwu0
    have huU0 : ∑ i, v i • bU i = (0 : U) := Subtype.ext <| by
      simpa [u, Submodule.coe_sum, SetLike.val_smul] using hu0
    have hv0 : ∀ i, v i = 0 := fun i ↦ by
      have := Fintype.linearIndependent_iff.mp bU.linearIndependent v huU0 i
      exact this
    exact ⟨hα0, hv0⟩
  -- Every `x i` is transcendental over `ℂ` and `1, x_0, ..., x_{m-1}` span `L(D')`.
  have hx_tr : ∀ i : Fin m, Transcendental ℂ (x i) := fun i halg ↦ by
    obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
    have hsum : algebraMap ℂ F (-c) + ∑ j, (if j = i then (1 : ℂ) else 0) • x j = 0 := by
      simp [hc]
    have h1 := (hlin (-c) _ hsum).2 i
    simp at h1
  have hspan_x : ∀ f ∈ riemannRochSpace D',
      ∃ (α : ℂ) (v : Fin m → ℂ), f = algebraMap ℂ F α + ∑ i, v i • x i := by
    intro f hf
    have htop : (⟨f, hf⟩ : riemannRochSpace D') ∈ W1 ⊔ U := by
      rw [hWU.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨w, hw, u, hu, hEq⟩ := Submodule.mem_sup.mp htop
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨α, fun i ↦ bU.repr ⟨u, hu⟩ i, ?_⟩
    have hu_eq : u = ∑ i, bU.repr ⟨u, hu⟩ i • (bU i : riemannRochSpace D') := by
      have h := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    have hval := congrArg Subtype.val hEq.symm
    rw [hu_eq] at hval
    simpa [oneV, x, Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def] using hval
  have hgen_x : IntermediateField.adjoin ℂ (Set.range x) = ⊤ := by
    apply le_antisymm le_top
    rw [← hD'_bir]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨f, hf, g, hg, hg0, rfl⟩
    have hmem : ∀ z ∈ riemannRochSpace D', z ∈ IntermediateField.adjoin ℂ (Set.range x) := by
      intro z hz
      obtain ⟨α, v, rfl⟩ := hspan_x z hz
      refine add_mem (IntermediateField.algebraMap_mem _ α) (sum_mem fun i _ ↦ ?_)
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ (v i))
        (IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)
    exact div_mem (hmem f hf) (hmem g hg)
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let x₁ := x i0
  let x₂ := x i1
  let x₃ := x i2
  have hx₁ : Transcendental ℂ x₁ := hx_tr i0
  have hlin3 : ∀ α β γ δ : ℂ,
      algebraMap ℂ F α + algebraMap ℂ F β * x₁ + algebraMap ℂ F γ * x₂ +
        algebraMap ℂ F δ * x₃ = 0 → α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
    intro α β γ δ hEq
    let v : Fin m → ℂ := fun j ↦
      if j = i0 then β else if j = i1 then γ else if j = i2 then δ else 0
    have hsum : algebraMap ℂ F α + ∑ j, v j • x j = 0 := by
      have hs : ∑ j : Fin m, v j • x j =
          algebraMap ℂ F β * x₁ + algebraMap ℂ F γ * x₂ + algebraMap ℂ F δ * x₃ := by
        have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
        have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm,
            Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
        have hrest : ∑ j ∈ ((Finset.univ.erase i0).erase i1).erase i2, v j • x j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj2 : j ≠ i2 := (Finset.mem_erase.mp hj).1
            have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hj0 : j ≠ i0 :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
            simp [v, hj0, hj1, hj2]
        rw [hrest, add_zero]
        simp [v, x₁, x₂, x₃, h01.symm, h02.symm, h12.symm, Algebra.smul_def, add_assoc]
      rw [hs, ← add_assoc, ← add_assoc]; exact hEq
    obtain ⟨hα, hv⟩ := hlin α v hsum
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    refine ⟨hα, ?_, ?_, ?_⟩
    · simpa [v] using hv i0
    · simpa [v, h01.symm] using hv i1
    · simpa [v, h02.symm, h12.symm] using hv i2
  -- Conductor for `ℂ[x_0, ..., x_{m-1}]`.
  obtain ⟨c, hcA, hc0, hcond⟩ := exists_conductor_of_adjoin_eq_top hF (by omega) x hx₁ hgen_x
  let S₀ : Set (Place ℂ F) := {R : Place ℂ F | ∀ i, x i ∈ R.integers}
  -- Derivation `D_x = d / dx₁`.
  have _ : FiniteDimensional ℂ⟮x₁⟯ F := hF.finiteDimensional_adjoin hx₁
  have _ : CharZero ℂ⟮x₁⟯ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⟮x₁⟯).injective
  have _ : Algebra.IsSeparable ℂ⟮x₁⟯ F := inferInstance
  let Dx : Derivation ℂ F F := derivativeOfSeparating hx₁
  have hDx_x₁ : Dx x₁ = 1 := derivativeOfSeparating_self hx₁
  let x₂' : F := Dx x₂
  let x₃' : F := Dx x₃
  let x₂'' : F := Dx x₂'
  have hx₂''0 : x₂'' ≠ 0 := fun h0 ↦ by
    obtain ⟨α, hα⟩ := (derivativeOfSeparating_eq_zero_iff hF hex hx₁ x₂').mp h0
    have hdz : Dx (x₂ - algebraMap ℂ F α * x₁) = 0 := by
      rw [map_sub, Dx.leibniz, Dx.map_algebraMap, smul_eq_mul, smul_eq_mul, hDx_x₁]
      change x₂' - (algebraMap ℂ F α * 1 + x₁ * 0) = 0
      rw [hα]; ring
    obtain ⟨β, hβ⟩ := (derivativeOfSeparating_eq_zero_iff hF hex hx₁ _).mp hdz
    have hrel : algebraMap ℂ F (-β) + algebraMap ℂ F (-α) * x₁ +
        algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x₃ = 0 := by
      rw [map_neg, map_neg, map_one, map_zero, zero_mul, add_zero, one_mul, hβ]; ring
    exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
  -- Pick ONE good reference place `Q`.
  have hKx₁ : IsFunctionField ℂ ℂ⟮x₁⟯ := hx₁.isFunctionField_adjoin
  let S_bad : Set (Place ℂ F) :=
    (D'.support : Set (Place ℂ F)) ∪
    {R | R.ord c ≠ 0} ∪ {R | R.ord x₂' ≠ 0} ∪ {R | R.ord x₃' ≠ 0} ∪
    {R | R.ord x₂'' ≠ 0} ∪ {R | Place.ramificationIdx ℂ⟮x₁⟯ R ≠ 1}
  have hS_bad_fin : S_bad.Finite :=
    ((((D'.support.finite_toSet.union (Place.finite_setOf_ord_ne_zero hF c)).union
      (Place.finite_setOf_ord_ne_zero hF x₂')).union
      (Place.finite_setOf_ord_ne_zero hF x₃')).union
      (Place.finite_setOf_ord_ne_zero hF x₂'')).union
      (Place.finite_setOf_ramificationIdx_ne_one (k := ℂ) (F := ℂ⟮x₁⟯) hKx₁)
  obtain ⟨Q, hQnotBad⟩ := ((infinite_place hF).sdiff hS_bad_fin).nonempty
  have hQ_supp : Q ∉ D'.support := fun h ↦ hQnotBad.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hQc0 : Q.ord c = 0 := by
    by_contra h; exact hQnotBad.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hQx₂'0 : Q.ord x₂' = 0 := by
    by_contra h; exact hQnotBad.2 (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hQx₃'0 : Q.ord x₃' = 0 := by
    by_contra h; exact hQnotBad.2 (Or.inl (Or.inl (Or.inr h)))
  have hQram : Place.ramificationIdx ℂ⟮x₁⟯ Q = 1 := by
    by_contra h; exact hQnotBad.2 (Or.inr h)
  have hDQ0 : D'.coeff Q = 0 := by
    by_contra h; exact hQ_supp (WeilDivisor.mem_support_iff.mpr h)
  have hQ_S₀ : ∀ i, x i ∈ Q.integers := fun i ↦ by
    rcases eq_or_ne (x i) 0 with h0 | h0
    · rw [h0]; exact zero_mem _
    · have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (hx_mem i) Q
      rw [hDQ0, neg_zero] at h
      exact Q.mem_integers_iff_ord_nonneg.mpr h
  have hQx₂'_int : x₂' ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hQx₂'0.ge
  have hQx₃'_int : x₃' ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hQx₃'0.ge
  let b : Fin m → ℂ := fun i ↦ placeEval hF Q ⟨x i, hQ_S₀ i⟩
  let b₁ := b i0
  let b₂ := b i1
  let b₃ := b i2
  let m₂ := placeEval hF Q ⟨x₂', hQx₂'_int⟩
  let m₃ := placeEval hF Q ⟨x₃', hQx₃'_int⟩
  let L₁ : F := (x₂ - algebraMap ℂ F b₂) - algebraMap ℂ F m₂ * (x₁ - algebraMap ℂ F b₁)
  let L₂ : F := (x₃ - algebraMap ℂ F b₃) - algebraMap ℂ F m₃ * (x₁ - algebraMap ℂ F b₁)
  have hDxL₁ : Dx L₁ = x₂' - algebraMap ℂ F m₂ := by
    dsimp only [L₁]
    rw [map_sub, map_sub, Dx.map_algebraMap, sub_zero, Dx.leibniz, Dx.map_algebraMap, map_sub,
      Dx.map_algebraMap, sub_zero, hDx_x₁, smul_eq_mul, smul_eq_mul]
    change x₂' - (algebraMap ℂ F m₂ * 1 + (x₁ - algebraMap ℂ F b₁) * 0) = x₂' - algebraMap ℂ F m₂
    ring
  have hDxL₂ : Dx L₂ = x₃' - algebraMap ℂ F m₃ := by
    dsimp only [L₂]
    rw [map_sub, map_sub, Dx.map_algebraMap, sub_zero, Dx.leibniz, Dx.map_algebraMap, map_sub,
      Dx.map_algebraMap, sub_zero, hDx_x₁, smul_eq_mul, smul_eq_mul]
    change x₃' - (algebraMap ℂ F m₃ * 1 + (x₁ - algebraMap ℂ F b₁) * 0) = x₃' - algebraMap ℂ F m₃
    ring
  let W₀ : F := Dx L₂ * L₁ - L₂ * Dx L₁
  have hL₁0 : L₁ ≠ 0 := fun h0 ↦ by
    have hrel : algebraMap ℂ F (m₂ * b₁ - b₂) + algebraMap ℂ F (-m₂) * x₁ +
        algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x₃ = 0 := by
      have : algebraMap ℂ F (m₂ * b₁ - b₂) + algebraMap ℂ F (-m₂) * x₁ +
          algebraMap ℂ F 1 * x₂ + algebraMap ℂ F 0 * x₃ = L₁ := by
        simp only [L₁, map_sub, map_mul, map_neg, map_one, map_zero]; ring
      rw [this, h0]
    exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.1
  have hW₀0 : W₀ ≠ 0 := fun h0 ↦ by
    have hquot : Dx (L₂ / L₁) = 0 := by
      have hmul : Dx L₂ = Dx (L₂ / L₁) * L₁ + (L₂ / L₁) * Dx L₁ := by
        have h := Dx.leibniz (L₂ / L₁) L₁
        rw [div_mul_cancel₀ _ hL₁0, smul_eq_mul, smul_eq_mul] at h
        linear_combination h
      have hnum : Dx (L₂ / L₁) * L₁ * L₁ = W₀ := by
        have h1 : (Dx (L₂ / L₁) * L₁) * L₁ = (Dx L₂ - (L₂ / L₁) * Dx L₁) * L₁ := by
          rw [eq_sub_of_add_eq hmul.symm]
        rw [h1, sub_mul, mul_right_comm (L₂ / L₁) (Dx L₁) L₁, div_mul_cancel₀ _ hL₁0]
      rw [h0] at hnum
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right hL₁0)).resolve_right hL₁0
    obtain ⟨γ, hγ⟩ := (derivativeOfSeparating_eq_zero_iff hF hex hx₁ (L₂ / L₁)).mp hquot
    have hL₂_eq : L₂ = algebraMap ℂ F γ * L₁ := by
      have := congrArg (· * L₁) hγ
      rw [div_mul_cancel₀ _ hL₁0] at this
      exact this.symm
    have hrel : algebraMap ℂ F ((m₃ * b₁ - b₃) - γ * (m₂ * b₁ - b₂)) +
        algebraMap ℂ F (γ * m₂ - m₃) * x₁ + algebraMap ℂ F (-γ) * x₂ +
        algebraMap ℂ F 1 * x₃ = 0 := by
      have : algebraMap ℂ F ((m₃ * b₁ - b₃) - γ * (m₂ * b₁ - b₂)) +
          algebraMap ℂ F (γ * m₂ - m₃) * x₁ + algebraMap ℂ F (-γ) * x₂ +
          algebraMap ℂ F 1 * x₃ = L₂ - algebraMap ℂ F γ * L₁ := by
        simp only [L₁, L₂, map_sub, map_mul, map_neg, map_one]; ring
      rw [this, hL₂_eq, sub_self]
    exact one_ne_zero (hlin3 _ _ _ _ hrel).2.2.2
  let f_tan : F := x₂' * (algebraMap ℂ F b₁ - x₁) - (algebraMap ℂ F b₂ - x₂)
  have hf_tan0 : f_tan ≠ 0 := fun h0 ↦ by
    have hD : Dx f_tan = x₂'' * (algebraMap ℂ F b₁ - x₁) := by
      simp only [f_tan, map_sub, Derivation.leibniz, Derivation.map_algebraMap, zero_sub,
        hDx_x₁, smul_eq_mul, x₂'', x₂']
      ring
    rw [h0, map_zero] at hD
    have hb1x1 : algebraMap ℂ F b₁ - x₁ ≠ 0 := fun h ↦ by
      have hrel : algebraMap ℂ F b₁ + algebraMap ℂ F (-1) * x₁ +
          algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x₃ = 0 := by
        simp only [map_neg, map_one, map_zero]; linear_combination h
      exact neg_ne_zero.mpr one_ne_zero (hlin3 _ _ _ _ hrel).2.1
    exact mul_ne_zero hx₂''0 hb1x1 hD.symm
  -- Helper: for any `P ∈ S₀` with `D'.coeff P = 0`, `systemField (D' - P) = ℂ(u_P i)`.
  have hFP_eq : ∀ (P : Place ℂ F), (hPS₀ : ∀ i, x i ∈ P.integers) → D'.coeff P = 0 →
      systemField (D' - WeilDivisor.ofPoint P) =
        IntermediateField.adjoin ℂ (Set.range fun i : Fin m ↦
          (x i - algebraMap ℂ F (placeEval hF P ⟨x i, hPS₀ i⟩)) /
            (x₁ - algebraMap ℂ F (placeEval hF P ⟨x₁, hPS₀ i0⟩))) := by
    intro P hPS₀ hDP0
    let aP : Fin m → ℂ := fun i ↦ placeEval hF P ⟨x i, hPS₀ i⟩
    let yP : Fin m → F := fun i ↦ x i - algebraMap ℂ F (aP i)
    have hyP_mem : ∀ i, yP i ∈ riemannRochSpace (D' - WeilDivisor.ofPoint P) := fun i ↦ by
      have hmemD : yP i ∈ riemannRochSpace D' := sub_mem (hx_mem i) (by
        have := Submodule.smul_mem (riemannRochSpace D') (aP i) h1_mem
        simpa [Algebra.smul_def] using this)
      rcases eq_or_ne (yP i) 0 with h0 | h0
      · rw [h0]; exact zero_mem _
      · rw [mem_riemannRochSpace_iff_neg_le_ord h0]
        intro R
        by_cases hRP : R = P
        · rcases hRP with rfl
          rw [WeilDivisor.coeff_sub, hDP0, WeilDivisor.coeff_ofPoint_self]
          have h1 := (R.mem_filtration_iff_le_ord h0).mp
            (sub_placeEval_mem_filtration_one hF R ⟨x i, hPS₀ i⟩)
          omega
        · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hRP, sub_zero]
          exact (mem_riemannRochSpace_iff_neg_le_ord h0).mp hmemD R
    have hyP_li : LinearIndependent ℂ (fun i ↦ (⟨yP i, hyP_mem i⟩ :
        riemannRochSpace (D' - WeilDivisor.ofPoint P))) := by
      rw [Fintype.linearIndependent_iff]
      intro v hv
      have hval : ∑ i, v i • yP i = 0 := by simpa using congrArg Subtype.val hv
      have hsum : algebraMap ℂ F (-(∑ i, v i * aP i)) + ∑ i, v i • x i = 0 := by
        rw [map_neg, map_sum, ← hval]
        have heq : ∑ i, v i • yP i =
            ∑ i, v i • x i - ∑ i, algebraMap ℂ F (v i * aP i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [yP, Algebra.smul_def, map_mul]
          ring
        rw [heq]; ring
      exact (hlin _ v hsum).2
    have hdimDP : Module.finrank ℂ (riemannRochSpace (D' - WeilDivisor.ofPoint P)) = m := by
      rw [← Divisor.dim_def]
      have h := dim_sub_ofPoint_eq_of_isDivisorBPF hF hD'_bpf P
      omega
    have _ := finiteDimensional_riemannRochSpace hF (D' - WeilDivisor.ofPoint P)
    have hspan_y : Submodule.span ℂ (Set.range yP) =
        riemannRochSpace (D' - WeilDivisor.ofPoint P) := by
      apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hyP_mem i))
      have htop_sub : Submodule.span ℂ (Set.range fun i ↦
          (⟨yP i, hyP_mem i⟩ : riemannRochSpace (D' - WeilDivisor.ofPoint P))) = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| by
          rw [finrank_span_eq_card hyP_li, Fintype.card_fin, hdimDP]
      have hsub : ∀ z : riemannRochSpace (D' - WeilDivisor.ofPoint P),
          z ∈ Submodule.span ℂ (Set.range fun i ↦
            (⟨yP i, hyP_mem i⟩ : riemannRochSpace (D' - WeilDivisor.ofPoint P))) →
          (z : F) ∈ Submodule.span ℂ (Set.range yP) := fun z hz ↦ by
        induction hz using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨i, rfl⟩ := hu
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero => exact zero_mem _
        | add u v _ _ hu hv => exact add_mem hu hv
        | smul α u _ hu => exact Submodule.smul_mem _ α hu
      intro f hf
      exact hsub ⟨f, hf⟩ (htop_sub.symm ▸ Submodule.mem_top)
    have hy0_ne : yP i0 ≠ 0 := fun h0 ↦ by
      have hrel : algebraMap ℂ F (-aP i0) + algebraMap ℂ F 1 * x₁ +
          algebraMap ℂ F 0 * x₂ + algebraMap ℂ F 0 * x₃ = 0 := by
        simp only [map_neg, map_one, map_zero, zero_mul, add_zero, one_mul]
        have : -algebraMap ℂ F (aP i0) + x₁ = yP i0 := by simp [yP, x₁]; ring
        rw [this, h0]
      exact one_ne_zero (hlin3 _ _ _ _ hrel).2.1
    exact systemField_eq_adjoin_of_span hyP_mem hspan_y (hyP_mem i0) hy0_ne
  -- Bad fibre places `S_Q`.
  let S_Q : Set (Place ℂ F) :=
    {Q} ∪ S_bad ∪ {R | R.ord L₁ ≠ 0} ∪ {R | R.ord W₀ ≠ 0}
  have hS_Q_fin : S_Q.Finite :=
    (((Set.finite_singleton Q).union hS_bad_fin).union
      (Place.finite_setOf_ord_ne_zero hF L₁)).union
      (Place.finite_setOf_ord_ne_zero hF W₀)
  let BadFibre : Set (Place ℂ F) :=
    ⋃ R ∈ (S_Q \ {Q}), {P : Place ℂ F | ∃ (hPS₀ : ∀ i, x i ∈ P.integers)
      (_ : Algebra.IsIntegral (systemField (D' - WeilDivisor.ofPoint P)) F),
      D'.coeff P = 0 ∧ placeEval hF P ⟨x₁, hPS₀ i0⟩ ≠ b₁ ∧
      R.restrict ℂ (systemField (D' - WeilDivisor.ofPoint P)) =
        Q.restrict ℂ (systemField (D' - WeilDivisor.ofPoint P))}
  have hBadFibre_fin : BadFibre.Finite :=
    (hS_Q_fin.subset Set.sdiff_subset).biUnion fun R hR ↦
      birational_projection_badFibre_finite hF hm3 hx₁ hlin3 hcA hc0 hcond hQ_S₀ hQc0 hFP_eq R hR.2
  let B_all : Set (Place ℂ F) :=
    B ∪ {P | ¬ IsDivisorBPF (D' - WeilDivisor.ofPoint P)} ∪ S_bad ∪
    {P | P.ord (x₁ - algebraMap ℂ F b₁) ≠ 0} ∪
    {P | P.ord L₁ ≠ 0} ∪ {P | P.ord f_tan ≠ 0} ∪ BadFibre
  have hB_all_fin : B_all.Finite :=
    (((((hB.union (cofinite_isDivisorBPF_sub_ofPoint hF hD'_bpf (by omega) hD'_bir)).union
      hS_bad_fin).union (Place.finite_setOf_ord_ne_zero hF _)).union
      (Place.finite_setOf_ord_ne_zero hF L₁)).union
      (Place.finite_setOf_ord_ne_zero hF f_tan)).union hBadFibre_fin
  obtain ⟨P, hPnot⟩ := ((infinite_place hF).sdiff hB_all_fin).nonempty
  have hPnotB : P ∉ B := fun h ↦
    hPnot.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  have hP_bpf' : IsDivisorBPF (D' - WeilDivisor.ofPoint P) := by
    by_contra h; exact hPnot.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  have hPnotSbad : P ∉ S_bad := fun h ↦ hPnot.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hP_x1b1 : P.ord (x₁ - algebraMap ℂ F b₁) = 0 := by
    by_contra h; exact hPnot.2 (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hP_L1 : P.ord L₁ = 0 := by
    by_contra h; exact hPnot.2 (Or.inl (Or.inl (Or.inr h)))
  have hP_ftan : P.ord f_tan = 0 := by
    by_contra h; exact hPnot.2 (Or.inl (Or.inr h))
  have hPnotFibre : P ∉ BadFibre := fun h ↦ hPnot.2 (Or.inr h)
  have hP_supp : P ∉ D'.support := fun h ↦
    hPnotSbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hDP0 : D'.coeff P = 0 := by
    by_contra h; exact hP_supp (WeilDivisor.mem_support_iff.mpr h)
  have hPc0 : P.ord c = 0 := by
    by_contra h; exact hPnotSbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hPx₂'0 : P.ord x₂' = 0 := by
    by_contra h; exact hPnotSbad (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hPram : Place.ramificationIdx ℂ⟮x₁⟯ P = 1 := by
    by_contra h; exact hPnotSbad (Or.inr h)
  have hP_S₀ : ∀ i, x i ∈ P.integers := fun i ↦ by
    rcases eq_or_ne (x i) 0 with h0 | h0
    · rw [h0]; exact zero_mem _
    · have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (hx_mem i) P
      rw [hDP0, neg_zero] at h
      exact P.mem_integers_iff_ord_nonneg.mpr h
  have hD'P_eq : D' - WeilDivisor.ofPoint P =
      (D - WeilDivisor.ofPoint P) + Divisor.principal hF u₀ := by dsimp only [D']; abel
  refine ⟨P, hPnotB, (isDivisorBPF_add_principal hF _ u₀).mp (hD'P_eq ▸ hP_bpf'), ?_⟩
  rw [← systemField_add_principal hF _ u₀, ← hD'P_eq]
  by_contra hFP_ne
  refine birational_projection_contradiction hF hm3 hx_mem hx₁ hlin3 hcA hc0 hcond hQ_S₀
    hQx₂'_int hQx₃'_int hQram hP_S₀ hDP0 hPc0 hPx₂'0 hPram hP_x1b1 hFP_eq
    rfl rfl hDxL₁ hDxL₂ rfl rfl hL₁0 hW₀0 hf_tan0 hP_L1 hP_ftan ?_ hFP_ne
  intro Q' hQ'neQ hInt ha1_ne hQ'res
  have hQ'notSQ : Q' ∉ S_Q := fun hmem ↦
    hPnotFibre (Set.mem_iUnion₂.mpr
      ⟨Q', ⟨hmem, hQ'neQ⟩, hP_S₀, hInt, hDP0, ha1_ne, hQ'res⟩)
  have hQ'notSbad : Q' ∉ S_bad := fun h ↦ hQ'notSQ (Or.inl (Or.inl (Or.inr h)))
  have hQ'_supp : Q' ∉ D'.support := fun h ↦
    hQ'notSbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h; exact hQ'_supp (WeilDivisor.mem_support_iff.mpr h)
  · by_contra h; exact hQ'notSbad (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · by_contra h; exact hQ'notSbad (Or.inl (Or.inl (Or.inr h)))
  · by_contra h; exact hQ'notSQ (Or.inr h)

end BirationalProjection

end

end AlgebraicGeometry.K3Projective
