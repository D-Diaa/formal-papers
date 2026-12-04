module

public import PaperLib.AlgebraicTopology.CharacteristicClass.EquivariantFormality
public import PaperLib.Geometry.HamiltonianCircle.CartanCohomology

/-!
# Trivial-Action Cartan Decomposition and Standard Lean axioms Equivariant Formality

Establishes the canonical `ℝ`-linear decomposition
$H^k_{S^1,\mathrm{dR}}(F) \simeq \prod_{j=0}^{\lfloor k/2 \rfloor} H^{k-2j}_{\mathrm{dR}}(F)$
and standard Lean axioms equivariant formality for any smooth manifold `F` equipped with a trivial
`Circle`
action.

## Main declarations

- `TauCeti.cartanTrivialFwd`, `TauCeti.cartanTrivialEquiv`: canonical `ℝ`-linear decomposition of
  $H^k_{S^1,\mathrm{dR}}(F)$ into ordinary de Rham cohomology summands when `Circle` acts
  trivially on `F`.
- `TauCeti.isEquivariantlyFormal_of_trivialAction`: standard Lean axioms equivariant formality of
  `(cartanMulU I F, cartanFiberRestrict I F)` for trivial `Circle`-actions.
-/

@[expose] public section

noncomputable section

open Manifold PaperLib.Geometry.Symplectic.HamiltonianCircle
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section TrivialAction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [MulAction Circle F] [ContMDiffSMul (𝓡 1) I ∞ Circle F]

/-- Every form component of a Cartan cocycle on a manifold with trivial `Circle`-action is closed
in ordinary de Rham cohomology. -/
theorem mem_closedForms_component_of_trivial
    (htriv : ∀ (g : Circle) (x : F), g • x = x) {k : ℕ} (η : cartanCocycles I F k) (q : ℕ) :
    η.1.1 q ∈ closedForms I F q := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  have hX := circleIntegralVectorField_eq_zero_of_trivial I htriv
  have h0 : cartanDiffRaw I F η.1 (q + 1) = 0 :=
    congrArg (fun x ↦ x.1 (q + 1)) (LinearMap.mem_ker.mp η.2)
  simpa [hX] using h0

/-- Component projection linear map for `cartanTrivialEquiv`. -/
def cartanTrivialFwd (htriv : ∀ (g : Circle) (x : F), g • x = x) (k : ℕ) :
    cartanEquivCohomology I F k →ₗ[ℝ]
      ∀ j : Fin (k / 2 + 1), deRhamCohomology I F (k - 2 * j.1) :=
  have hX := circleIntegralVectorField_eq_zero_of_trivial I htriv
  Submodule.liftQ (cartanCoboundaries I F k)
    { toFun := fun η j ↦ deRhamCohomology.mk I (k - 2 * j.1)
        ⟨η.1.1 (k - 2 * j.1), mem_closedForms_component_of_trivial I F htriv η (k - 2 * j.1)⟩
      map_add' := fun η₁ η₂ ↦ funext fun j ↦ by
        rw [Pi.add_apply, ← map_add]; rfl
      map_smul' := fun c η ↦ funext fun j ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]; rfl }
    fun η hη ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      funext j
      rw [Pi.zero_apply, deRhamCohomology.mk_eq_zero_iff]
      rw [mem_cartanCoboundaries_iff] at hη
      cases k with
      | zero =>
        simp only [cartanCoboundariesData_zero, Submodule.mem_bot] at hη
        dsimp only
        rw [hη]; exact zero_mem _
      | succ k' =>
        obtain ⟨τ, hτ⟩ := hη
        cases hdeg : k' + 1 - 2 * j.1 with
        | zero =>
          have h0 : (cartanDiff I F k' τ).1 0 = η.1.1 0 := congrArg (fun x ↦ x.1 0) hτ
          rw [coe_cartanDiff, cartanDiffRaw_zero, hX, SmoothForm.interior_zero_field,
            neg_zero] at h0
          change η.1.1 0 ∈ exactForms I F 0
          rw [← h0]; exact zero_mem _
        | succ r =>
          change η.1.1 (r + 1) ∈ exactForms I F (r + 1)
          rw [exactForms_succ, LinearMap.mem_range]
          refine ⟨τ.1 r, ?_⟩
          have hr : (cartanDiff I F k' τ).1 (r + 1) = η.1.1 (r + 1) :=
            congrArg (fun x ↦ x.1 (r + 1)) hτ
          simpa [hX] using hr

@[simp]
theorem cartanTrivialFwd_mk (htriv : ∀ (g : Circle) (x : F), g • x = x) (k : ℕ)
    (η : cartanCocycles I F k) (j : Fin (k / 2 + 1)) :
    cartanTrivialFwd I F htriv k (cartanEquivCohomology.mk I F k η) j =
      deRhamCohomology.mk I (k - 2 * j.1)
        ⟨η.1.1 (k - 2 * j.1), mem_closedForms_component_of_trivial I F htriv η (k - 2 * j.1)⟩ :=
  rfl

/-- Canonical `ℝ`-linear isomorphism
$H^k_{S^1,\mathrm{dR}}(F) \simeq_{\mathbb{R}}
\prod_{j=0}^{\lfloor k/2 \rfloor} H^{k-2j}_{\mathrm{dR}}(F)$
for any smooth manifold `F` on which `Circle` acts trivially. -/
def cartanTrivialEquiv (htriv : ∀ (g : Circle) (x : F), g • x = x) (k : ℕ) :
    cartanEquivCohomology I F k ≃ₗ[ℝ]
      ∀ j : Fin (k / 2 + 1), deRhamCohomology I F (k - 2 * j.1) := by
  have hX := circleIntegralVectorField_eq_zero_of_trivial I htriv
  refine LinearEquiv.ofBijective (cartanTrivialFwd I F htriv k) ⟨?_, ?_⟩
  · intro α₁ α₂ hα'
    rw [← sub_eq_zero]
    have hα : cartanTrivialFwd I F htriv k (α₁ - α₂) = 0 := by rw [map_sub, hα', sub_self]
    generalize α₁ - α₂ = α at hα ⊢
    obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I F k α
    rw [cartanEquivCohomology.mk_eq_zero_iff]
    cases k with
    | zero =>
      have hj0 := congrFun hα ⟨0, by omega⟩
      rw [cartanTrivialFwd_mk, Pi.zero_apply, deRhamCohomology.mk_eq_zero_iff] at hj0
      dsimp only [Nat.zero_sub] at hj0
      rw [exactForms_zero, Submodule.mem_bot] at hj0
      have hzero : η.1 = 0 := by
        apply Subtype.ext; funext q
        cases q with
        | zero => exact hj0
        | succ r => exact η.1.2.1 (r + 1) (by omega)
      rw [hzero]; exact zero_mem _
    | succ k' =>
      have hex (r : ℕ) : ∃ ψ : SmoothForm I F ℝ r, mextDerivₗ I r ψ = η.1.1 (r + 1) ∧
          (¬ (r ≤ k' ∧ Even (k' - r)) → ψ = 0) := by
        by_cases hr : r ≤ k' ∧ Even (k' - r)
        · rcases hr.2 with ⟨m, hm⟩
          have hm_lt : m < (k' + 1) / 2 + 1 := by omega
          have hdeg : (k' + 1) - 2 * m = r + 1 := by omega
          have hj := congrFun hα ⟨m, hm_lt⟩
          rw [cartanTrivialFwd_mk, Pi.zero_apply, deRhamCohomology.mk_eq_zero_iff] at hj
          have hj' : η.1.1 (r + 1) ∈ exactForms I F (r + 1) := hdeg ▸ hj
          rw [exactForms_succ, LinearMap.mem_range] at hj'
          obtain ⟨ψ, hψ⟩ := hj'
          exact ⟨ψ, hψ, fun hnot ↦ (hnot hr).elim⟩
        · refine ⟨0, ?_, fun _ ↦ rfl⟩
          rw [map_zero]
          exact (η.1.2.1 (r + 1) fun ⟨hle, m, hm⟩ ↦ hr ⟨by omega, ⟨m, by omega⟩⟩).symm
      choose ψ hψ_eq hψ_supp using hex
      have hψ_coch : ψ ∈ cartanCochains I F k' :=
        (mem_cartanCochains_iff I F ψ).mpr ⟨hψ_supp, fun q ↦ by simp [hX]⟩
      refine ⟨⟨ψ, hψ_coch⟩, ?_⟩
      apply Subtype.ext; funext q
      cases q with
      | zero =>
        simp only [coe_cartanDiff, cartanDiffRaw_zero, hX, SmoothForm.interior_zero_field, neg_zero]
        by_cases h0 : Even (k' + 1)
        · rcases h0 with ⟨m, hm⟩
          have hm_lt : m < (k' + 1) / 2 + 1 := by omega
          have hdeg : (k' + 1) - 2 * m = 0 := by omega
          have hj := congrFun hα ⟨m, hm_lt⟩
          rw [cartanTrivialFwd_mk, Pi.zero_apply, deRhamCohomology.mk_eq_zero_iff] at hj
          have hj' : η.1.1 0 ∈ exactForms I F 0 := hdeg ▸ hj
          rw [exactForms_zero, Submodule.mem_bot] at hj'
          exact hj'.symm
        · exact (η.1.2.1 0 fun ⟨_, hev⟩ ↦ h0 (by simpa using hev)).symm
      | succ r =>
        simp only [coe_cartanDiff, cartanDiffRaw_succ, hX, SmoothForm.interior_zero_field, sub_zero]
        exact hψ_eq r
  · intro c
    choose φ hφ using
      fun j : Fin (k / 2 + 1) ↦ deRhamCohomology.mk_surjective I (k - 2 * j.1) (c j)
    have hdeg_div (q : ℕ) (hq : q ≤ k ∧ Even (k - q)) : k - 2 * ((k - q) / 2) = q := by
      rcases hq.2 with ⟨m, hm⟩; omega
    let ηFam : CartanFormFamily I F := fun q ↦
      if hq : q ≤ k ∧ Even (k - q) then
        SmoothForm.castDegree (hdeg_div q hq) (φ ⟨(k - q) / 2, by omega⟩).1
      else 0
    have hη_coch : ηFam ∈ cartanCochains I F k :=
      (mem_cartanCochains_iff I F ηFam).mpr ⟨fun q hq ↦ dite_eq_right hq, fun q ↦ by simp [hX]⟩
    have hη_coc : (⟨ηFam, hη_coch⟩ : cartanCochains I F k) ∈ cartanCocycles I F k := by
      rw [mem_cartanCocycles_iff]
      apply Subtype.ext; funext q
      cases q with
      | zero => simp [hX]
      | succ r =>
        simp only [coe_cartanDiff, cartanDiffRaw_succ, hX, SmoothForm.interior_zero_field,
          sub_zero, Submodule.coe_zero, Pi.zero_apply]
        dsimp only [ηFam]
        split_ifs with hr
        · let jr : Fin (k / 2 + 1) := ⟨(k - r) / 2, by omega⟩
          have hc_jr : mextDerivₗ I (k - 2 * jr.1) (φ jr).1 = 0 :=
            (mem_closedForms_iff_mextDerivₗ_eq_zero I (φ jr).1).mp (φ jr).2
          rw [SmoothForm.mextDerivₗ_castDegree]
          change SmoothForm.castDegree _ (mextDerivₗ I (k - 2 * jr.1) (φ jr).1) = 0
          rw [hc_jr, map_zero]
        · exact map_zero _
    refine ⟨cartanEquivCohomology.mk I F k ⟨⟨ηFam, hη_coch⟩, hη_coc⟩, funext fun j ↦ ?_⟩
    rw [cartanTrivialFwd_mk]
    have hj_cond : k - 2 * j.1 ≤ k ∧ Even (k - (k - 2 * j.1)) :=
      ⟨by omega, ⟨j.1, by omega⟩⟩
    have hj_idx : (k - (k - 2 * j.1)) / 2 = j.1 := by omega
    have heval : ηFam (k - 2 * j.1) = (φ j).1 := by
      dsimp only [ηFam]
      rw [dite_eq_left hj_cond]
      have hcast_eq : ∀ (j₁ : Fin (k / 2 + 1)) (hdeg : k - 2 * j₁.1 = k - 2 * j.1),
          j₁ = j → SmoothForm.castDegree hdeg (φ j₁).1 = (φ j).1 := by
        rintro _ _ rfl; rfl
      exact hcast_eq ⟨(k - (k - 2 * j.1)) / 2, by omega⟩ (hdeg_div _ hj_cond) (Fin.ext hj_idx)
    exact (congrArg (deRhamCohomology.mk I (k - 2 * j.1)) (Subtype.ext heval)).trans (hφ j)

@[simp]
theorem cartanTrivialEquiv_mk (htriv : ∀ (g : Circle) (x : F), g • x = x) (k : ℕ)
    (η : cartanCocycles I F k) (j : Fin (k / 2 + 1)) :
    cartanTrivialEquiv I F htriv k (cartanEquivCohomology.mk I F k η) j =
      deRhamCohomology.mk I (k - 2 * j.1)
        ⟨η.1.1 (k - 2 * j.1), mem_closedForms_component_of_trivial I F htriv η (k - 2 * j.1)⟩ :=
  rfl

/-- Standard Lean axioms equivariant formality for any smooth manifold `F` on which `Circle` acts
  trivially. -/
theorem isEquivariantlyFormal_of_trivialAction (htriv : ∀ (g : Circle) (x : F), g • x = x) :
    AlgebraicTopology.IsEquivariantlyFormal (cartanMulU I F) (cartanFiberRestrict I F) := by
  have hX := circleIntegralVectorField_eq_zero_of_trivial I htriv
  let zIdx (k : ℕ) : Fin (k / 2 + 1) := ⟨0, Nat.succ_pos _⟩
  let s (k : ℕ) : deRhamCohomology I F k →ₗ[ℝ] cartanEquivCohomology I F k :=
    ((cartanTrivialEquiv I F htriv k).symm.toLinearMap).comp
      (LinearMap.single ℝ (fun j : Fin (k / 2 + 1) ↦ deRhamCohomology I F (k - 2 * j.1))
        (zIdx k))
  have hs_comp (k : ℕ) : (cartanFiberRestrict I F k).comp (s k) = LinearMap.id := by
    ext c
    obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
    let ηFam : CartanFormFamily I F := fun q ↦
      if h : q = k then SmoothForm.castDegree h.symm φ.1 else 0
    have hcoch : ηFam ∈ cartanCochains I F k :=
      (mem_cartanCochains_iff I F ηFam).mpr
        ⟨fun q hq ↦ dite_eq_right fun heq ↦ hq ⟨by omega, by subst heq; simp⟩,
          fun q ↦ by simp [hX]⟩
    have hcoc : (⟨ηFam, hcoch⟩ : cartanCochains I F k) ∈ cartanCocycles I F k := by
      rw [mem_cartanCocycles_iff]
      apply Subtype.ext; funext q
      cases q with
      | zero => simp [hX]
      | succ r =>
        simp only [coe_cartanDiff, cartanDiffRaw_succ, hX, SmoothForm.interior_zero_field,
          sub_zero, Submodule.coe_zero, Pi.zero_apply]
        dsimp only [ηFam]
        split_ifs with hr
        · subst hr
          simpa using (mem_closedForms_iff_mextDerivₗ_eq_zero I φ.1).mp φ.2
        · exact map_zero _
    have hs_eq : s k (deRhamCohomology.mk I k φ) =
        cartanEquivCohomology.mk I F k ⟨⟨ηFam, hcoch⟩, hcoc⟩ := by
      apply (cartanTrivialEquiv I F htriv k).injective
      dsimp only [s, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply]
      funext j
      rw [cartanTrivialEquiv_mk]
      rcases j with ⟨_ | m, hj_lt⟩
      · change LinearMap.single ℝ (fun i : Fin (k / 2 + 1) ↦ deRhamCohomology I F (k - 2 * i.1))
            (zIdx k) (deRhamCohomology.mk I k φ) (zIdx k) = _
        rw [LinearMap.single_apply, Pi.single_eq_same]
        congr 1; apply Subtype.ext; simp [ηFam]
      · have hjne : (⟨m + 1, hj_lt⟩ : Fin (k / 2 + 1)) ≠ zIdx k := fun h ↦ by
          have := congrArg Fin.val h; dsimp [zIdx] at this; omega
        rw [LinearMap.single_apply, Pi.single_eq_of_ne hjne]
        have hne : k - 2 * (m + 1) ≠ k := by omega
        have hz : ηFam (k - 2 * (m + 1)) = 0 := dite_eq_right hne
        exact ((congrArg (deRhamCohomology.mk I _) (Subtype.ext hz)).trans (map_zero _)).symm
    rw [LinearMap.comp_apply, hs_eq, cartanFiberRestrict_mk, LinearMap.id_apply]
    congr 1; apply Subtype.ext; simp [ηFam]
  have hf_eval (k : ℕ) (α : cartanEquivCohomology I F k) :
      cartanFiberRestrict I F k α = cartanTrivialEquiv I F htriv k α (zIdx k) := by
    obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I F k α
    rfl
  have hmulU_zero (k : ℕ) (α : cartanEquivCohomology I F k) :
      cartanTrivialEquiv I F htriv (k + 2) (cartanMulU I F k α) (zIdx (k + 2)) = 0 := by
    obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I F k α
    rw [cartanMulU_mk, cartanTrivialEquiv_mk]
    dsimp only [zIdx]
    rw [deRhamCohomology.mk_eq_zero_iff]
    change η.1.1 (k + 2) ∈ exactForms I F (k + 2)
    rw [η.1.2.1 (k + 2) (by omega)]; exact zero_mem _
  have hdeg_succ (k : ℕ) (m : ℕ) : (k + 2) - 2 * (m + 1) = k - 2 * m := by omega
  have hmulU_succ (k : ℕ) (α : cartanEquivCohomology I F k) (i : Fin (k / 2 + 1)) :
      LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I F) (hdeg_succ k i.1)
        (cartanTrivialEquiv I F htriv (k + 2) (cartanMulU I F k α)
          ⟨i.1 + 1, by have := i.isLt; omega⟩) =
        cartanTrivialEquiv I F htriv k α i := by
    obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I F k α
    rw [cartanMulU_mk, cartanTrivialEquiv_mk, cartanTrivialEquiv_mk]
    have hq (a b : ℕ) (hab : a = b) (ψ : closedForms I F a) (θ : closedForms I F b)
        (hψθ : SmoothForm.castDegree hab ψ.1 = θ.1) :
        LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I F) hab (deRhamCohomology.mk I a ψ) =
          deRhamCohomology.mk I b θ := by
      subst hab
      exact congrArg (deRhamCohomology.mk I a) (Subtype.ext hψθ)
    have hform_cast (a b : ℕ) (hab : a = b) : SmoothForm.castDegree hab (η.1.1 a) = η.1.1 b := by
      subst hab; rfl
    exact hq _ _ (hdeg_succ k i.1) _ _ (hform_cast _ _ (hdeg_succ k i.1))
  refine AlgebraicTopology.IsEquivariantlyFormal.of_section s hs_comp
    (fun k α₁ α₂ h ↦ ?_) (fun k ↦ ?_) ?_ ?_
  · apply (cartanTrivialEquiv I F htriv k).injective
    funext i
    rw [← hmulU_succ k α₁ i, ← hmulU_succ k α₂ i, h]
  · apply le_antisymm
    · intro α hα
      rw [LinearMap.mem_ker, hf_eval] at hα
      rw [LinearMap.mem_range]
      let c : ∀ i : Fin (k / 2 + 1), deRhamCohomology I F (k - 2 * i.1) := fun i ↦
        LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I F) (hdeg_succ k i.1)
          (cartanTrivialEquiv I F htriv (k + 2) α ⟨i.1 + 1, by have := i.isLt; omega⟩)
      refine ⟨(cartanTrivialEquiv I F htriv k).symm c, ?_⟩
      apply (cartanTrivialEquiv I F htriv (k + 2)).injective
      funext j
      rcases j with ⟨_ | m, hj_lt⟩
      · change cartanTrivialEquiv I F htriv (k + 2) (cartanMulU I F k _) (zIdx (k + 2)) =
            cartanTrivialEquiv I F htriv (k + 2) α (zIdx (k + 2))
        rw [hmulU_zero, hα]
      · have hm_lt : m < k / 2 + 1 := by omega
        apply (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I F) (hdeg_succ k m)).injective
        simpa only [c] using
          (hmulU_succ k ((cartanTrivialEquiv I F htriv k).symm c) ⟨m, hm_lt⟩).trans
            (congrFun (LinearEquiv.apply_symm_apply (cartanTrivialEquiv I F htriv k) c) ⟨m, hm_lt⟩)
    · intro α hα
      obtain ⟨β, rfl⟩ := hα
      exact cartanFiberRestrict_cartanMulU I F k β
  · rw [eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker, hf_eval] at hα
    rw [Submodule.mem_bot]
    apply (cartanTrivialEquiv I F htriv 0).injective
    funext j
    have hj0 : j = zIdx 0 := Fin.ext (by have := j.isLt; omega)
    subst hj0
    simpa using hα
  · rw [eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker, hf_eval] at hα
    rw [Submodule.mem_bot]
    apply (cartanTrivialEquiv I F htriv 1).injective
    funext j
    have hj0 : j = zIdx 1 := Fin.ext (by have := j.isLt; omega)
    subst hj0
    simpa using hα

end TrivialAction

end TauCeti

end
