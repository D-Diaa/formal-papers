module

public import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy

import PaperLib.GroupTheory.Coxeter.DihedralBruhat
import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import PaperLib.GroupTheory.Coxeter.SmallRootBipodality.Lorentzian
import PaperLib.GroupTheory.Coxeter.SmallRootBipodality.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.GroupTheory.Coxeter.Geometric.RankTwo

/-!
# Bipodality of `m`-Small Roots (Dyer 2022)

For an arbitrary Coxeter system `cs : CoxeterSystem M W` (with no finiteness assumptions on `B` or
`W`), this module completes the proof of Dyer's bipodality theorem for `m`-small roots:

1. `CoxeterSystem.ncard_le_neg_one_le_simple_reflection_of_even`: for `i ≠ j`, `4 ≤ M i j` even,
   and `w ∈ cs.minRightCosetReps (cs.parabolic {i, j})`,
   `|{τ ∈ cs.rootInversions w | B(τ, α_i) ≤ -1}| ≤
    |{τ ∈ cs.rootInversions w | B(τ, s_i α_j) ≤ -1}|`.
2. `CoxeterSystem.domDepth_le_of_isMaxDihedral_finite` and
   `CoxeterSystem.domDepth_le_of_isMaxDihedral`: for every maximal dihedral reflection subgroup
   `H` (finite or infinite), every canonical simple root `α ∈ cs.canonicalSimpleRoots H`, and
   every non-simple positive root `β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H`,
   `cs.domDepth α ≤ cs.domDepth β`.
3. `CoxeterSystem.IsBipodal` and its closure API (`isBipodal_empty`, `isBipodal_posGeometricRoots`,
   `isBipodal_sInter`, `isBipodal_iInter`, `isBipodal_sUnion`, `isBipodal_iUnion`).
4. `CoxeterSystem.isBipodal_smallRoots`: for every `m : ℕ`, `cs.smallRoots m` is bipodal
   (`thm:Dyer`).
5. Non-vacuity witnesses `smallRootBipodality_infiniteDihedral_witness` and
   `smallRootBipodality_evenDihedral_witness`.

## Source correspondence

* Dyer (2022), bipodality of `m`-small roots: `CoxeterSystem.isBipodal_smallRoots`.
-/

public section

namespace CoxeterSystem

section EvenDihedralComparison

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Part 3: Even-order simple-reflection comparison (`4 ≤ M i j`, `Even (M i j)`) -/

private lemma span_insert_eq_of_mem_not_mem {P : Submodule ℝ (B →₀ ℝ)} {a b : B →₀ ℝ}
    (ha : a ∈ P ⊔ Submodule.span ℝ ({b} : Set (B →₀ ℝ))) (haP : a ∉ P) :
    P ⊔ Submodule.span ℝ ({b} : Set (B →₀ ℝ)) = P ⊔ Submodule.span ℝ ({a} : Set (B →₀ ℝ)) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hq
  have ht : t ≠ 0 := fun h0 ↦ haP (by simpa [h0] using hp)
  refine le_antisymm
    (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.add_mem _ (Submodule.mem_sup_left hp)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))))))
  have hb : b = t⁻¹ • (p + t • b) - t⁻¹ • p := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]; module
  have hmem : t⁻¹ • (p + t • b) - t⁻¹ • p ∈
      P ⊔ Submodule.span ℝ ({p + t • b} : Set (B →₀ ℝ)) :=
    Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_left (P.smul_mem _ hp))
  rwa [← hb] at hmem

private lemma card_le_of_fiber_partition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F G : Finset α} (φ : α → β) (C : β → Set α) [∀ b, DecidablePred (· ∈ C b)]
    (hcover : ∀ x ∈ F \ G, x ∈ C (φ x))
    (hdisj : ∀ b₁ ∈ (F \ G).image φ, ∀ b₂ ∈ (F \ G).image φ, b₁ ≠ b₂ →
      ∀ x ∈ F ∪ G, x ∈ C b₁ → x ∉ C b₂)
    (hfib : ∀ b ∈ (F \ G).image φ, (F.filter (· ∈ C b)).card ≤ (G.filter (· ∈ C b)).card) :
    F.card ≤ G.card := by
  set Bs := (F \ G).image φ
  have hdisj_fib (H : Finset α) (hH : H ⊆ F ∪ G) :
      (Bs : Set β).PairwiseDisjoint (fun b ↦ H.filter (· ∈ C b)) := fun b₁ hb₁ b₂ hb₂ hne ↦
    Finset.disjoint_filter.mpr fun x hx hx1 hx2 ↦ hdisj b₁ hb₁ b₂ hb₂ hne x (hH hx) hx1 hx2
  set Fcov := Bs.biUnion (fun b ↦ F.filter (· ∈ C b))
  set Gcov := Bs.biUnion (fun b ↦ G.filter (· ∈ C b))
  have hFcov_sub : Fcov ⊆ F := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hGcov_sub : Gcov ⊆ G := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hrest_sub : F \ Fcov ⊆ G \ Gcov := fun x hx ↦ by
    obtain ⟨hxF, hxncov⟩ := Finset.mem_sdiff.mp hx
    have hxG : x ∈ G := by_contra fun hnotG ↦
      hxncov (Finset.mem_biUnion.mpr ⟨φ x, Finset.mem_image_of_mem φ
        (Finset.mem_sdiff.mpr ⟨hxF, hnotG⟩),
        Finset.mem_filter.mpr ⟨hxF, hcover x (Finset.mem_sdiff.mpr ⟨hxF, hnotG⟩)⟩⟩)
    refine Finset.mem_sdiff.mpr ⟨hxG, fun hGcov ↦ ?_⟩
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hGcov
    exact hxncov (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr
      ⟨hxF, (Finset.mem_filter.mp hxb).2⟩⟩)
  calc F.card = (F \ Fcov).card + Fcov.card := (Finset.card_sdiff_add_card_eq_card hFcov_sub).symm
    _ = (F \ Fcov).card + ∑ b ∈ Bs, (F.filter (· ∈ C b)).card := by
        rw [Finset.card_biUnion (hdisj_fib F Finset.subset_union_left)]
    _ ≤ (G \ Gcov).card + ∑ b ∈ Bs, (G.filter (· ∈ C b)).card :=
        Nat.add_le_add (Finset.card_le_card hrest_sub) (Finset.sum_le_sum hfib)
    _ = (G \ Gcov).card + Gcov.card := by
        rw [Finset.card_biUnion (hdisj_fib G Finset.subset_union_right)]
    _ = G.card := Finset.card_sdiff_add_card_eq_card hGcov_sub

private lemma ncard_le_neg_one_subspace_of_even {i j : B} (hij : i ≠ j)
    (hm4 : 4 ≤ M i j) (heven : Even (M i j)) {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B))) {τ₀ : B →₀ ℝ}
    (hτ₀_inv : τ₀ ∈ cs.rootInversions w)
    (hτ₀_i : M.geometricForm τ₀ (Finsupp.single i 1) ≤ -1)
    (hτ₀_si : -1 < M.geometricForm τ₀
      (cs.geometricRepresentation (cs.simple i) (Finsupp.single j 1))) :
    let U := Submodule.span ℝ ({Finsupp.single i 1, Finsupp.single j 1} : Set (B →₀ ℝ)) ⊔
      Submodule.span ℝ ({τ₀} : Set (B →₀ ℝ))
    ({τ ∈ cs.rootInversions w | τ ∈ U ∧ M.geometricForm τ (Finsupp.single i 1) ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w | τ ∈ U ∧ M.geometricForm τ
        (cs.geometricRepresentation (cs.simple i) (Finsupp.single j 1)) ≤ -1}).ncard := by
  classical
  intro U
  set m := M i j; set ψ := Real.pi / (m : ℝ); set c := Real.cos ψ; set s := Real.sin ψ
  set αi : B →₀ ℝ := Finsupp.single i 1; set αj : B →₀ ℝ := Finsupp.single j 1
  set siαj : B →₀ ℝ := cs.geometricRepresentation (cs.simple i) αj
  set P : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ ({αi, αj} : Set (B →₀ ℝ))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hψ_pos : 0 < ψ := div_pos Real.pi_pos hm0
  have hψ_le : ψ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm4)
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
  have hc_ge : Real.sqrt 2 / 2 ≤ c := by
    simpa [Real.cos_pi_div_four] using
      Real.strictAntiOn_cos.antitoneOn ⟨hψ_pos.le, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hψ_le
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ψ]
  have hBii : M.geometricForm αi αi = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.single_mem_geometricRoots i)
  have hBjj : M.geometricForm αj αj = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.single_mem_geometricRoots j)
  have hBij : M.geometricForm αi αj = -c := by
    rw [M.geometricForm_single_single]; simp [c, ψ, m]
  have hBji : M.geometricForm αj αi = -c := by rw [M.geometricForm_comm, hBij]
  have hsiαj_eq : siαj = αj + (2 * c) • αi := by
    dsimp only [siαj]; rw [cs.geometricRepresentation_simple, M.geometricReflection_apply, hBij]
    simp only [mul_neg]; module
  have hBsi (v : B →₀ ℝ) : M.geometricForm v siαj =
      M.geometricForm v αj + 2 * c * M.geometricForm v αi := by
    rw [hsiαj_eq, map_add, map_smul, smul_eq_mul]
  have hP_pos : cs.posGeometricRoots ∩ (P : Set (B →₀ ℝ)) =
      cs.posSubRoots (cs.parabolic ({i, j} : Set B)) := by
    have hmax := cs.isMaxDihedralReflectionSubgroup_parabolic_pair hij
    have hsp := (cs.isMaxDihedralReflectionSubgroup_iff_posSubRoots_eq_span hmax.1).mp hmax
    rw [cs.canonicalSimpleRoots_parabolic, Set.image_pair] at hsp; exact hsp.symm
  have hP_disj : ∀ γ ∈ cs.rootInversions w, γ ∉ P := fun γ hγinv hγP ↦
    cs.not_mem_rootInversions_of_mem_posSubRoots hw
      (hP_pos ▸ ⟨cs.rootInversions_subset_posGeometricRoots w hγinv, hγP⟩) hγinv
  have hαiU : αi ∈ U := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
  have hαjU : αj ∈ U := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hτ₀U : τ₀ ∈ U := Submodule.mem_sup_right (Submodule.subset_span rfl)
  -- Orthonormalize `{αi, αj, τ₀}` to `{e₁, e₂, v₃}`
  set e₁ : B →₀ ℝ := αi
  set e₂ : B →₀ ℝ := s⁻¹ • (αj + c • e₁)
  set v₃ : B →₀ ℝ := τ₀ - M.geometricForm τ₀ e₁ • e₁ - M.geometricForm τ₀ e₂ • e₂
  have hBe11 : M.geometricForm e₁ e₁ = 1 := hBii
  have hBe12 : M.geometricForm e₁ e₂ = 0 := by
    simp only [e₂, map_smul, map_add, smul_eq_mul, hBii, hBij]; field_simp [hs_pos.ne']; ring
  have hBe22 : M.geometricForm e₂ e₂ = 1 := by
    simp only [e₂, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      hBii, hBjj, hBij, hBji]
    have : s ^ 2 = 1 - c ^ 2 := by linarith
    field_simp [hs_pos.ne']; nlinarith only [this]
  have hBv31 : M.geometricForm v₃ e₁ = 0 := by
    simp only [v₃, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBe11, M.geometricForm_comm e₂ e₁, hBe12]; ring
  have hBv32 : M.geometricForm v₃ e₂ = 0 := by
    simp only [v₃, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBe22, hBe12]; ring
  have hdecomp : ∀ v ∈ U, ∃ t : ℝ,
      v = M.geometricForm v e₁ • e₁ + M.geometricForm v e₂ • e₂ + t • v₃ := fun v hv ↦ by
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hq
    have hαj_e : αj = s • e₂ - c • e₁ := by
      simp only [e₂, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; module
    have hτ₀_e : τ₀ = M.geometricForm τ₀ e₁ • e₁ + M.geometricForm τ₀ e₂ • e₂ + v₃ := by
      simp only [v₃]; module
    have hlin : a • αi + b • αj + t • τ₀ =
        (a - b * c + t * M.geometricForm τ₀ e₁) • e₁ +
        (b * s + t * M.geometricForm τ₀ e₂) • e₂ + t • v₃ := by
      conv_lhs => rw [hαj_e, hτ₀_e]; rfl
      simp only [e₁]; module
    refine ⟨t, ?_⟩
    have hx : M.geometricForm (a • αi + b • αj + t • τ₀) e₁ =
        a - b * c + t * M.geometricForm τ₀ e₁ := by
      rw [hlin]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hBe11, M.geometricForm_comm e₂ e₁, hBe12, hBv31]; ring
    have hy : M.geometricForm (a • αi + b • αj + t • τ₀) e₂ =
        b * s + t * M.geometricForm τ₀ e₂ := by
      rw [hlin]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hBe22, hBe12, hBv32]; ring
    rw [hx, hy]; exact hlin
  have hBτ₀_self : M.geometricForm τ₀ τ₀ = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp (cs.rootInversions_subset_posGeometricRoots w hτ₀_inv)).1
  have hBτ₀_id : M.geometricForm τ₀ τ₀ =
      M.geometricForm τ₀ e₁ ^ 2 + M.geometricForm τ₀ e₂ ^ 2 + M.geometricForm v₃ v₃ := by
    have hτ₀_e : τ₀ = M.geometricForm τ₀ e₁ • e₁ + M.geometricForm τ₀ e₂ • e₂ + v₃ := by
      simp only [v₃]; module
    conv_lhs => rw [hτ₀_e]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBe11, hBe22, hBe12, M.geometricForm_comm e₂ e₁, hBv31, hBv32,
      M.geometricForm_comm e₁ v₃, M.geometricForm_comm e₂ v₃]; ring
  rcases lt_trichotomy (M.geometricForm v₃ v₃) 0 with hneg | hzero | hpos
  · -- Case 3: Lorentzian (`B(v₃, v₃) < 0`)
    set r₃ := Real.sqrt (-M.geometricForm v₃ v₃)
    have hr₃_pos : 0 < r₃ := Real.sqrt_pos.mpr (by linarith)
    have hr₃_sq : r₃ ^ 2 = -M.geometricForm v₃ v₃ := Real.sq_sqrt (by linarith)
    set e₃ : B →₀ ℝ := r₃⁻¹ • v₃
    have hBe33 : M.geometricForm e₃ e₃ = -1 := by
      simp only [e₃, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have : M.geometricForm v₃ v₃ = -(r₃ ^ 2) := by linarith
      rw [this]; field_simp [hr₃_pos.ne']
    have hBe31 : M.geometricForm e₃ e₁ = 0 := by
      simp only [e₃, map_smul, LinearMap.smul_apply, smul_eq_mul, hBv31, mul_zero]
    have hBe32 : M.geometricForm e₃ e₂ = 0 := by
      simp only [e₃, map_smul, LinearMap.smul_apply, smul_eq_mul, hBv32, mul_zero]
    have hBe3v3 : M.geometricForm e₃ v₃ = -r₃ := by
      simp only [e₃, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have : M.geometricForm v₃ v₃ = -(r₃ ^ 2) := by linarith
      rw [this]; field_simp [hr₃_pos.ne']
    let z : (B →₀ ℝ) →ₗ[ℝ] ℝ := -M.geometricForm e₃
    have hz_eq (v : B →₀ ℝ) : z v = -M.geometricForm e₃ v := rfl
    have hLor_decomp : ∀ v ∈ U,
        v = M.geometricForm v e₁ • e₁ + M.geometricForm v e₂ • e₂ + z v • e₃ := fun v hv ↦ by
      obtain ⟨t, ht⟩ := hdecomp v hv
      have hzv : z v = t * r₃ := by
        rw [hz_eq, ht]
        simp only [map_add, map_smul, smul_eq_mul, hBe31, hBe32, hBe3v3]; ring
      conv_lhs => rw [ht]
      rw [hzv]; simp only [e₃, smul_smul, mul_inv_cancel_right₀ hr₃_pos.ne']
    have hLor_form : ∀ v ∈ U, ∀ u ∈ U,
        M.geometricForm v u = M.geometricForm v e₁ * M.geometricForm u e₁ +
          M.geometricForm v e₂ * M.geometricForm u e₂ - z v * z u := fun v hv u hu ↦ by
      conv_lhs => rw [hLor_decomp v hv, hLor_decomp u hu]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hBe11, hBe22, hBe33, hBe12, M.geometricForm_comm e₂ e₁, hBe31, hBe32,
        M.geometricForm_comm e₁ e₃, M.geometricForm_comm e₂ e₃]; ring
    have hz_τ₀ : 0 < z τ₀ := by
      have : z τ₀ = r₃ := by
        rw [hz_eq, show τ₀ = M.geometricForm τ₀ e₁ • e₁ + M.geometricForm τ₀ e₂ • e₂ + v₃ by
          simp only [v₃]; module]
        simp only [map_add, map_smul, smul_eq_mul, hBe31, hBe32, hBe3v3]; ring
      linarith
    have hz_pos_U : ∀ γ ∈ cs.posGeometricRoots, γ ∈ U → γ ∉ P → 0 < z γ := by
      set R : Set W := {t | ∃ γ : cs.posGeometricRoots, γ.1 ∈ U ∧ (cs.reflectionOfPosRoot γ).1 = t}
      set K : Subgroup W := Subgroup.closure R
      have hK_refl : cs.IsReflectionSubgroup K :=
        cs.isReflectionSubgroup_iff_exists_subset.mpr
          ⟨R, fun t ⟨γ, _, hγ⟩ ↦ hγ ▸ (cs.reflectionOfPosRoot γ).2, rfl⟩
      have hK_roots : cs.posSubRoots K = cs.posGeometricRoots ∩ (U : Set (B →₀ ℝ)) := by
        ext γ; constructor
        · rintro ⟨hγpos, hγK⟩
          refine ⟨hγpos, ?_⟩
          have hsub := cs.geometricRepresentation_sub_mem_of_closure (U := U)
            (fun t ht ↦ ht) hγK γ
          rw [cs.geometricRepresentation_reflectionOfPosRoot_apply,
            cs.geometricForm_self_of_mem_geometricRoots
              (cs.mem_posGeometricRoots.mp hγpos).1] at hsub
          have h2 : (-2 : ℝ) • γ ∈ U := by
            convert hsub using 1; module
          simpa using U.smul_mem (-2 : ℝ)⁻¹ h2
        · rintro ⟨hγpos, hγU⟩
          exact ⟨hγpos, Subgroup.subset_closure ⟨⟨γ, hγpos⟩, hγU, rfl⟩⟩
      have hinv_simple (k : B) : cs.rootInversions (cs.simple k) = {Finsupp.single k 1} := by
        simpa using cs.rootInversions_mul_simple_of_not_isRightDescent
          (g := (1 : W)) (i := k) (by simp [CoxeterSystem.IsRightDescent])
      have hαiK : αi ∈ cs.canonicalSimpleRoots K :=
        (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter
          ⟨αi, cs.single_mem_posGeometricRoots i⟩).mpr <| by
          rw [cs.reflectionOfPosRoot_single, hinv_simple]
          exact Set.Subset.antisymm (fun _ h ↦ h.1)
            (Set.singleton_subset_iff.mpr
              ⟨rfl, hK_roots.symm ▸ ⟨cs.single_mem_posGeometricRoots i, hαiU⟩⟩)
      have hαjK : αj ∈ cs.canonicalSimpleRoots K :=
        (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter
          ⟨αj, cs.single_mem_posGeometricRoots j⟩).mpr <| by
          rw [cs.reflectionOfPosRoot_single, hinv_simple]
          exact Set.Subset.antisymm (fun _ h ↦ h.1)
            (Set.singleton_subset_iff.mpr
              ⟨rfl, hK_roots.symm ▸ ⟨cs.single_mem_posGeometricRoots j, hαjU⟩⟩)
      have hβ_y_neg : ∀ β ∈ cs.canonicalSimpleRoots K, β ≠ αi → β ≠ αj →
          M.geometricForm β e₁ ≤ 0 ∧ M.geometricForm β e₂ < 0 := fun β hβ hβi hβj ↦ by
        have hBi : M.geometricForm β αi ≤ 0 :=
          cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots hβ hαiK hβi
        have hBj : M.geometricForm β αj ≤ 0 :=
          cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots hβ hαjK hβj
        have hβU : β ∈ U := (hK_roots ▸ cs.canonicalSimpleRoots_subset_posSubRoots K hβ).2
        have hβ_self := cs.geometricForm_self_of_mem_geometricRoots
          (cs.mem_posGeometricRoots.mp hβ.1).1
        have hform := hLor_form β hβU β hβU
        have hsy : s * M.geometricForm β e₂ = M.geometricForm β αj + c * M.geometricForm β αi := by
          simp only [e₂, e₁, map_smul, map_add, smul_eq_mul]; field_simp [hs_pos.ne']
        refine ⟨hBi, ?_⟩
        by_contra hge; push Not at hge
        have hsy_nn : 0 ≤ s * M.geometricForm β e₂ := mul_nonneg hs_pos.le hge
        have hBi0 : M.geometricForm β αi = 0 := by nlinarith only [hsy, hsy_nn, hBi, hBj, hc_pos]
        rw [hBi0, mul_zero, add_zero] at hsy
        have hBj0 : M.geometricForm β αj = 0 := by linarith
        have he20 : M.geometricForm β e₂ = 0 := by
          have : s * M.geometricForm β e₂ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hs_pos.ne'
        rw [hβ_self, show M.geometricForm β e₁ = 0 from hBi0, he20] at hform
        nlinarith only [hform, sq_nonneg (z β)]
      have hex_β₀ : ∃ β₀ ∈ cs.canonicalSimpleRoots K, 0 < z β₀ := by
        by_contra hno; push Not at hno
        have hle := cs.linearMap_nonpos_of_posSubRoots hK_refl z hno τ₀
          (hK_roots.symm ▸ ⟨cs.rootInversions_subset_posGeometricRoots w hτ₀_inv, hτ₀U⟩)
        linarith
      obtain ⟨β₀, hβ₀K, hzβ₀⟩ := hex_β₀
      have hz_αi : z αi = 0 := by rw [hz_eq, hBe31, neg_zero]
      have hz_αj : z αj = 0 := by
        rw [hz_eq, show αj = s • e₂ - c • e₁ by
          simp only [e₁, e₂, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; module]
        simp only [map_sub, map_smul, smul_eq_mul, hBe32, hBe31]; ring
      have hβ₀i : β₀ ≠ αi := fun h ↦ by rw [h, hz_αi] at hzβ₀; exact lt_irrefl 0 hzβ₀
      have hβ₀j : β₀ ≠ αj := fun h ↦ by rw [h, hz_αj] at hzβ₀; exact lt_irrefl 0 hzβ₀
      obtain ⟨hx₀, hy₀⟩ := hβ_y_neg β₀ hβ₀K hβ₀i hβ₀j
      have hβ₀U : β₀ ∈ U := (hK_roots ▸ cs.canonicalSimpleRoots_subset_posSubRoots K hβ₀K).2
      have hz_all_can : ∀ β ∈ cs.canonicalSimpleRoots K, (-z) β ≤ 0 := fun β hβK ↦ by
        simp only [LinearMap.neg_apply, neg_nonpos]
        by_cases hβi : β = αi
        · rw [hβi, hz_αi]
        by_cases hβj : β = αj
        · rw [hβj, hz_αj]
        by_cases hβ0 : β = β₀
        · rw [hβ0]; exact hzβ₀.le
        obtain ⟨hxβ, hyβ⟩ := hβ_y_neg β hβK hβi hβj
        have hβU : β ∈ U := (hK_roots ▸ cs.canonicalSimpleRoots_subset_posSubRoots K hβK).2
        have hB0β : M.geometricForm β₀ β ≤ 0 :=
          cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots hβ₀K hβK (Ne.symm hβ0)
        have hform := hLor_form β₀ hβ₀U β hβU
        have hprod : 0 < z β₀ * z β := by nlinarith only [hB0β, hform, hx₀, hy₀, hxβ, hyβ]
        exact (pos_of_mul_pos_right hprod hzβ₀.le).le
      intro γ hγpos hγU hγP
      have hz_nn : 0 ≤ z γ := by
        have := cs.linearMap_nonpos_of_posSubRoots hK_refl (-z) hz_all_can γ
          (hK_roots.symm ▸ ⟨hγpos, hγU⟩)
        simpa using this
      refine lt_of_le_of_ne hz_nn (fun hz0 ↦ hγP ?_)
      have hγ_e := hLor_decomp γ hγU
      rw [← hz0, zero_smul, add_zero] at hγ_e
      rw [hγ_e]
      have he₁P : e₁ ∈ P := Submodule.subset_span (Set.mem_insert _ _)
      have he₂P : e₂ ∈ P := P.smul_mem _ (P.add_mem
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) (P.smul_mem _ he₁P))
      exact P.add_mem (P.smul_mem _ he₁P) (P.smul_mem _ he₂P)
    have hLor : ∀ γ ∈ cs.posGeometricRoots, γ ∈ U → γ ∉ P →
        1 - c ^ 2 < M.geometricForm γ αi ^ 2 + 2 * c * M.geometricForm γ αi * M.geometricForm γ αj +
          M.geometricForm γ αj ^ 2 := fun γ hγpos hγU hγP ↦ by
      have hzpos := hz_pos_U γ hγpos hγU hγP
      have hself := cs.geometricForm_self_of_mem_geometricRoots
        (cs.mem_posGeometricRoots.mp hγpos).1
      have hform := hLor_form γ hγU γ hγU
      have hsy : s * M.geometricForm γ e₂ = M.geometricForm γ αj + c * M.geometricForm γ αi := by
        simp only [e₂, e₁, map_smul, map_add, smul_eq_mul]; field_simp [hs_pos.ne']
      have hsq : s ^ 2 * (1 + z γ ^ 2) = M.geometricForm γ αi ^ 2 +
          2 * c * M.geometricForm γ αi * M.geometricForm γ αj + M.geometricForm γ αj ^ 2 := by
        have h1 : M.geometricForm γ e₁ ^ 2 + M.geometricForm γ e₂ ^ 2 = 1 + z γ ^ 2 := by linarith
        have h2 : s ^ 2 * M.geometricForm γ e₂ ^ 2 =
            (M.geometricForm γ αj + c * M.geometricForm γ αi) ^ 2 := by
          rw [← mul_pow, hsy]
        have h3 : s ^ 2 = 1 - c ^ 2 := by linarith
        nlinarith only [h1, h2, h3]
      nlinarith only [hsq, hcs, sq_pos_of_pos hs_pos, sq_pos_of_pos hzpos]
    -- Partition `S₀ ∩ U` by 2D subspaces `L(τ) = span {αj, τ}`
    set S₀U : Set (B →₀ ℝ) := {τ ∈ cs.rootInversions w | τ ∈ U ∧ M.geometricForm τ αi ≤ -1}
    set S₁U : Set (B →₀ ℝ) := {τ ∈ cs.rootInversions w | τ ∈ U ∧ M.geometricForm τ siαj ≤ -1}
    have hS₀_fin : S₀U.Finite := (cs.finite_rootInversions w).subset fun _ h ↦ h.1
    have hS₁_fin : S₁U.Finite := (cs.finite_rootInversions w).subset fun _ h ↦ h.1
    rw [Set.ncard_eq_toFinset_card S₀U hS₀_fin, Set.ncard_eq_toFinset_card S₁U hS₁_fin]
    let φ : (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) := fun τ ↦
      Submodule.span ℝ ({αj} : Set (B →₀ ℝ)) ⊔ Submodule.span ℝ ({τ} : Set (B →₀ ℝ))
    refine card_le_of_fiber_partition (F := hS₀_fin.toFinset) (G := hS₁_fin.toFinset)
      φ (fun L ↦ (L : Set (B →₀ ℝ)))
      (fun x _ ↦ Submodule.mem_sup_right (Submodule.subset_span rfl)) ?_ ?_
    · intro L₁ hL₁ L₂ hL₂ hne x hx hx1 hx2
      obtain ⟨τ₁, hτ₁, rfl⟩ := Finset.mem_image.mp hL₁
      obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.mp hL₂
      have hxinv : x ∈ cs.rootInversions w := by
        rcases Finset.mem_union.mp hx with h | h
        · exact (hS₀_fin.mem_toFinset.mp h).1
        · exact (hS₁_fin.mem_toFinset.mp h).1
      have hx_not_αj : x ∉ Submodule.span ℝ ({αj} : Set (B →₀ ℝ)) := fun hxsp ↦
        hP_disj x hxinv (Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp)) hxsp)
      exact hne ((span_insert_eq_of_mem_not_mem hx1 hx_not_αj).trans
        (span_insert_eq_of_mem_not_mem hx2 hx_not_αj).symm)
    · intro L hL
      obtain ⟨τ, hτ_sdiff, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨hτ_S0, hτ_nS1⟩ := Finset.mem_sdiff.mp hτ_sdiff
      obtain ⟨hτ_inv, hτU, hτ_i⟩ := hS₀_fin.mem_toFinset.mp hτ_S0
      have hτ_si : -1 < M.geometricForm τ siαj := by
        by_contra hle; push Not at hle
        exact hτ_nS1 (hS₁_fin.mem_toFinset.mpr ⟨hτ_inv, hτU, hle⟩)
      have hτ_j_gt : 2 * c - 1 < M.geometricForm τ αj := by
        rw [hBsi] at hτ_si; nlinarith only [hτ_si, hτ_i, hc_pos]
      have hτ_j_lt : M.geometricForm τ αj < 1 :=
        cs.geometricForm_lt_one_of_mem_rootInversions hw (by simp) hτ_inv
      have hsq2_lb : (1.414 : ℝ) < Real.sqrt 2 := by
        nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hτ_j_pos : 0 < M.geometricForm τ αj := by linarith
      have hτ_j_abs : |M.geometricForm αj τ| < 1 := by
        rw [M.geometricForm_comm]; exact abs_lt.mpr ⟨by linarith, hτ_j_lt⟩
      have hτ_pos := cs.rootInversions_subset_posGeometricRoots w hτ_inv
      obtain ⟨r, δ, hr2, hδ_can, hΔD, hBαjδ, hρ_mem, hρ_ex⟩ :=
        cs.exists_finite_dihedral_basis_of_single (k := j) hτ_pos hτ_j_abs
      set θ := Real.pi / (r : ℝ)
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have hθ_pos : 0 < θ := div_pos Real.pi_pos hr_pos
      have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos
        (by have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
            have : θ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
            linarith [Real.pi_pos])
      set D := cs.maxDihedralSubgroup αj τ
      have hL_eq : φ τ = Submodule.span ℝ ({αj, τ} : Set (B →₀ ℝ)) := by
        simp only [φ, ← Submodule.span_union, Set.singleton_union]
      have hD_pos : cs.posSubRoots D = cs.posGeometricRoots ∩ (φ τ : Set (B →₀ ℝ)) := by
        rw [hL_eq]; exact cs.posSubRoots_maxDihedralSubgroup αj τ
      have hL_le_U : φ τ ≤ U := sup_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hαjU))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hτU))
      let ρ (q : ℕ) : B →₀ ℝ :=
        (Real.sin (((q + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • αj +
        (Real.sin ((q : ℝ) * θ) / Real.sin θ) • δ
      have hρ_Bαj (q : ℕ) : M.geometricForm (ρ q) αj = Real.cos ((q : ℝ) * θ) := by
        simp only [ρ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hBjj, M.geometricForm_comm δ αj, show M.geometricForm αj δ = -Real.cos θ from hBαjδ,
          Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
        field_simp [hsinθ_pos.ne']; ring
      have hρ_zero : ρ 0 = αj := by
        simp [ρ, Real.sin_zero, div_self hsinθ_pos.ne']
      have hρ_last : ρ (r - 1) = δ := by
        have h1 : (((r - 1 : ℕ) : ℝ) + 1) * θ = Real.pi := by
          rw [← Nat.cast_add_one, show r - 1 + 1 = r by omega]
          simp [θ, mul_div_cancel₀ _ hr_pos.ne']
        have h2 : ((r - 1 : ℕ) : ℝ) * θ = Real.pi - θ := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), sub_mul,
            show (r : ℝ) * θ = Real.pi by simp [θ, mul_div_cancel₀ _ hr_pos.ne'], Nat.cast_one,
            one_mul]
        simp [ρ, h1, h2, Real.sin_pi, Real.sin_pi_sub, div_self hsinθ_pos.ne']
      have hτ_D : τ ∈ cs.posSubRoots D := hD_pos.symm ▸ ⟨hτ_pos, Submodule.mem_sup_right
        (Submodule.subset_span rfl)⟩
      obtain ⟨q₀, hq₀_lt, hτ_eq⟩ := hρ_ex τ hτ_D
      have hq₀1 : 1 ≤ q₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        have hτα : τ = αj := by rw [hτ_eq, h0]; exact hρ_zero
        exact hP_disj τ hτ_inv (hτα ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      have hr3 : 3 ≤ r := by
        by_contra hlt; have hr2_eq : r = 2 := by omega
        have hq01 : q₀ = 1 := by omega
        have hcos : M.geometricForm τ αj = 0 := by
          rw [hτ_eq, hρ_Bαj, hq01, Nat.cast_one, one_mul, show θ = Real.pi / 2 by simp [θ, hr2_eq],
            Real.cos_pi_div_two]
        linarith
      have hδ_pos : δ ∈ cs.posGeometricRoots :=
        cs.canonicalSimpleRoots_subset_posGeometricRoots D hδ_can
      have hδ_L : δ ∈ φ τ := (hD_pos ▸ cs.canonicalSimpleRoots_subset_posSubRoots D hδ_can).2
      have hδU : δ ∈ U := hL_le_U hδ_L
      have hδ_inv : δ ∈ cs.rootInversions w := by
        have hwinv_αj : 0 < cs.geometricRepresentation w⁻¹ αj := (cs.mem_posGeometricRoots.mp
          ((cs.posSubRoots_map_conj_of_minRightCosetReps (v := w⁻¹) (by simpa using hw)).1 αj
            ⟨cs.single_mem_posGeometricRoots j, by
              rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic (by simp)⟩)).2
        have hwinv_τ : cs.geometricRepresentation w⁻¹ τ < 0 :=
          (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hτ_inv).2).2
        refine cs.mem_rootInversions.mpr ⟨hδ_pos, cs.mem_negGeometricRoots.mpr
          ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
            (cs.mem_posGeometricRoots.mp hδ_pos).1, ?_⟩⟩
        by_contra hnotneg
        have hwinv_δ_pos : 0 < cs.geometricRepresentation w⁻¹ δ :=
          (cs.pos_or_neg_of_mem_geometricRoots
            ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
              (cs.mem_posGeometricRoots.mp hδ_pos).1)).resolve_right hnotneg
        have hc1 : 0 ≤ Real.sin (((q₀ + 1 : ℕ) : ℝ) * θ) / Real.sin θ := div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) hθ_pos.le)
            (by have : ((q₀ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast (show q₀ + 1 ≤ r by omega)
                calc ((q₀ + 1 : ℕ) : ℝ) * θ ≤ (r : ℝ) * θ :=
                      mul_le_mul_of_nonneg_right this hθ_pos.le
                  _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne'])) hsinθ_pos.le
        have hc2 : 0 < Real.sin ((q₀ : ℝ) * θ) / Real.sin θ := div_pos
          (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast (show 0 < q₀ by omega)) hθ_pos)
            (by have : (q₀ : ℝ) < r := by exact_mod_cast hq₀_lt
                calc (q₀ : ℝ) * θ < (r : ℝ) * θ := mul_lt_mul_of_pos_right this hθ_pos
                  _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne'])) hsinθ_pos
        have hpos_τ : 0 < cs.geometricRepresentation w⁻¹ τ := by
          rw [hτ_eq, map_add, map_smul, map_smul]
          exact add_pos_of_nonneg_of_pos (smul_nonneg hc1 hwinv_αj.le) (smul_pos hc2 hwinv_δ_pos)
        exact lt_asymm hpos_τ hwinv_τ
      -- Upper-tail characterization of `{q ∈ Icc 1 (r-1) | ρ q ∈ rootInversions w}`
      set Iw := (Finset.Icc 1 (r - 1)).filter fun q : ℕ ↦ ρ q ∈ cs.rootInversions w
      have hIw_ne : Iw.Nonempty := ⟨r - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hρ_last ▸ hδ_inv⟩⟩
      set k_w := Iw.min' hIw_ne
      have hk_w_mem : k_w ∈ Iw := Finset.min'_mem Iw hIw_ne
      have hk1 : 1 ≤ k_w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_w_mem).1).1
      have hIw_eq : Iw = Finset.Icc k_w (r - 1) := by
        ext q; simp only [Iw, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hq1, hqr⟩, hqinv⟩ ↦ ⟨Finset.min'_le Iw q (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hq1, hqr⟩, hqinv⟩), hqr⟩, fun ⟨hqk, hqr⟩ ↦ ⟨⟨by omega, hqr⟩, ?_⟩⟩
        rcases eq_or_lt_of_le hqk with rfl | hlt
        · exact (Finset.mem_filter.mp hk_w_mem).2
        · have hqpos : ρ q ∈ cs.posGeometricRoots := (hρ_mem q (by omega)).1
          have hwinv_kw : cs.geometricRepresentation w⁻¹ (ρ k_w) < 0 :=
            (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp
              (Finset.mem_filter.mp hk_w_mem).2).2).2
          have hwinv_δ : cs.geometricRepresentation w⁻¹ δ < 0 :=
            (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hδ_inv).2).2
          have hcomb : Real.sin (((k_w + 1 : ℕ) : ℝ) * θ) • ρ q =
              Real.sin (((q + 1 : ℕ) : ℝ) * θ) • ρ k_w +
              Real.sin (((q - k_w : ℕ) : ℝ) * θ) • δ := by
            simp only [ρ, smul_add, smul_smul, add_assoc]
            congr 1
            · congr 1; ring
            · rw [← add_smul]; congr 1
              have hsub_id : Real.sin (((k_w + 1 : ℕ) : ℝ) * θ) * Real.sin ((q : ℝ) * θ) -
                  Real.sin (((q + 1 : ℕ) : ℝ) * θ) * Real.sin ((k_w : ℝ) * θ) =
                  Real.sin θ * Real.sin (((q - k_w : ℕ) : ℝ) * θ) := by
                rw [Nat.cast_sub hlt.le, sub_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one,
                  add_mul, add_mul, one_mul, Real.sin_add, Real.sin_add, Real.sin_sub]; ring
              rw [show Real.sin (((q - k_w : ℕ) : ℝ) * θ) =
                (Real.sin (((k_w + 1 : ℕ) : ℝ) * θ) * Real.sin ((q : ℝ) * θ) -
                  Real.sin (((q + 1 : ℕ) : ℝ) * θ) * Real.sin ((k_w : ℝ) * θ)) / Real.sin θ by
                rw [hsub_id, mul_div_cancel_left₀ _ hsinθ_pos.ne']]
              ring
          have hs_kw : 0 < Real.sin (((k_w + 1 : ℕ) : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi
            (mul_pos (by exact_mod_cast (show 0 < k_w + 1 by omega)) hθ_pos)
            (by have : ((k_w + 1 : ℕ) : ℝ) < r := by exact_mod_cast (show k_w + 1 < r by omega)
                calc ((k_w + 1 : ℕ) : ℝ) * θ < (r : ℝ) * θ := mul_lt_mul_of_pos_right this hθ_pos
                  _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne'])
          have hs_q1 : 0 ≤ Real.sin (((q + 1 : ℕ) : ℝ) * θ) := Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg (Nat.cast_nonneg _) hθ_pos.le)
            (by have : ((q + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast (show q + 1 ≤ r by omega)
                calc ((q + 1 : ℕ) : ℝ) * θ ≤ (r : ℝ) * θ :=
                      mul_le_mul_of_nonneg_right this hθ_pos.le
                  _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne'])
          have hs_diff : 0 < Real.sin (((q - k_w : ℕ) : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi
            (mul_pos (by exact_mod_cast (show 0 < q - k_w by omega)) hθ_pos)
            (by have : ((q - k_w : ℕ) : ℝ) < r := by exact_mod_cast (show q - k_w < r by omega)
                calc ((q - k_w : ℕ) : ℝ) * θ < (r : ℝ) * θ := mul_lt_mul_of_pos_right this hθ_pos
                  _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne'])
          have hneg : cs.geometricRepresentation w⁻¹ (ρ q) < 0 := by
            have hsc : Real.sin (((k_w + 1 : ℕ) : ℝ) * θ) •
                cs.geometricRepresentation w⁻¹ (ρ q) < 0 := by
              rw [← map_smul, hcomb, map_add, map_smul, map_smul]
              exact add_neg_of_nonpos_of_neg (smul_nonpos_of_nonneg_of_nonpos hs_q1 hwinv_kw.le)
                (smul_neg_of_pos_of_neg hs_diff hwinv_δ)
            have h1 := smul_neg_of_pos_of_neg (inv_pos.mpr hs_kw) hsc
            rwa [smul_smul, inv_mul_cancel₀ hs_kw.ne', one_smul] at h1
          exact cs.mem_rootInversions.mpr ⟨hqpos, cs.mem_negGeometricRoots.mpr
            ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
              (cs.mem_posGeometricRoots.mp hqpos).1, hneg⟩⟩
      -- Identify fiber cardinalities with filtered `Finset.Icc k_w (r - 1)` cardinalities
      have hfib_card (S : Set (B →₀ ℝ)) (hSfin : S.Finite) (Ppred : (B →₀ ℝ) → Prop)
          [DecidablePred Ppred]
          (hSdef : ∀ x, x ∈ S ↔ x ∈ cs.rootInversions w ∧ x ∈ U ∧ Ppred x) :
          (hSfin.toFinset.filter (· ∈ (φ τ : Set (B →₀ ℝ)))).card =
            ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦ Ppred (ρ q)).card := by
        refine (Finset.card_bij (fun q _ ↦ ρ q) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
          (fun x hx ↦ ?_)).symm
        · obtain ⟨hqI, hqP⟩ := Finset.mem_filter.mp hq
          have hqinv : ρ q ∈ cs.rootInversions w :=
            (Finset.mem_filter.mp (show q ∈ Iw from hIw_eq.symm ▸ hqI)).2
          have hqL : ρ q ∈ φ τ := (hD_pos ▸ hρ_mem q (by
            have := (Finset.mem_Icc.mp hqI).2; omega)).2
          exact Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr
            ((hSdef _).mpr ⟨hqinv, hL_le_U hqL, hqP⟩), hqL⟩
        · have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1
          have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1
          have hcos : Real.cos ((q₁ : ℝ) * θ) = Real.cos ((q₂ : ℝ) * θ) := by
            rw [← hρ_Bαj q₁, ← hρ_Bαj q₂, heq]
          have hmul_eq : (q₁ : ℝ) * θ = (q₂ : ℝ) * θ := Real.strictAntiOn_cos.injOn
            ⟨mul_nonneg (Nat.cast_nonneg _) hθ_pos.le, by
              have : (q₁ : ℝ) ≤ r := by exact_mod_cast (show q₁ ≤ r by omega)
              calc (q₁ : ℝ) * θ ≤ (r : ℝ) * θ := mul_le_mul_of_nonneg_right this hθ_pos.le
                _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne']⟩
            ⟨mul_nonneg (Nat.cast_nonneg _) hθ_pos.le, by
              have : (q₂ : ℝ) ≤ r := by exact_mod_cast (show q₂ ≤ r by omega)
              calc (q₂ : ℝ) * θ ≤ (r : ℝ) * θ := mul_le_mul_of_nonneg_right this hθ_pos.le
                _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne']⟩ hcos
          exact_mod_cast mul_right_cancel₀ hθ_pos.ne' hmul_eq
        · obtain ⟨hxS, hxL⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxinv, -, hxP⟩ := (hSdef x).mp (hSfin.mem_toFinset.mp hxS)
          obtain ⟨q, hqlt, rfl⟩ := hρ_ex x (hD_pos.symm ▸
            ⟨cs.rootInversions_subset_posGeometricRoots w hxinv, hxL⟩)
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦
            hP_disj (ρ q) hxinv (h0 ▸ hρ_zero ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
          exact ⟨q, Finset.mem_filter.mpr ⟨hIw_eq ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hq1, by omega⟩, hxinv⟩, hxP⟩, rfl⟩
      rw [hfib_card S₀U hS₀_fin (fun x ↦ M.geometricForm x αi ≤ -1) (fun _ ↦ Iff.rfl),
        hfib_card S₁U hS₁_fin (fun x ↦ M.geometricForm x siαj ≤ -1) (fun _ ↦ Iff.rfl)]
      -- Analyze `u(δ) = s⁻¹ (B(δ, αi) + c B(δ, αj))`
      set uδ : ℝ := (M.geometricForm δ αi + c * M.geometricForm δ αj) / s
      have hBδj : M.geometricForm δ αj = -Real.cos θ := by rw [M.geometricForm_comm]; exact hBαjδ
      have hBδi_eq : M.geometricForm δ αi = c * Real.cos θ + s * uδ := by
        simp only [uδ, hBδj]; field_simp [hs_pos.ne']; ring
      have hρ_Bi (q : ℕ) : M.geometricForm (ρ q) αi =
          -c * Real.cos ((q : ℝ) * θ) + (s * uδ / Real.sin θ) * Real.sin ((q : ℝ) * θ) := by
        simp only [ρ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          show M.geometricForm αj αi = -c from hBji, hBδi_eq, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul, Real.sin_add]
        field_simp [hsinθ_pos.ne']; ring
      have hρ_Bsi (q : ℕ) : M.geometricForm (ρ q) siαj =
          (1 - 2 * c ^ 2) * Real.cos ((q : ℝ) * θ) +
            (2 * c * s * uδ / Real.sin θ) * Real.sin ((q : ℝ) * θ) := by
        rw [hBsi, hρ_Bαj, hρ_Bi]; ring
      have huδ_sq : Real.sin θ ^ 2 < uδ ^ 2 := by
        have hlor := hLor δ hδ_pos hδU (hP_disj δ hδ_inv)
        have hsc := Real.sin_sq_add_cos_sq θ
        have h1 : M.geometricForm δ αi ^ 2 + 2 * c * M.geometricForm δ αi * M.geometricForm δ αj +
            M.geometricForm δ αj ^ 2 = s ^ 2 * (Real.cos θ ^ 2 + uδ ^ 2) := by
          rw [hBδi_eq, hBδj]; nlinarith only [hcs]
        have h2 : 1 - c ^ 2 = s ^ 2 := by linarith
        nlinarith only [hlor, h1, h2, hsc, sq_pos_of_pos hs_pos]
      have huδ_neg : uδ < -Real.sin θ := by
        by_contra hge; push Not at hge
        have huδ_pos : Real.sin θ < uδ := by nlinarith only [huδ_sq, hge, hsinθ_pos]
        have hsin_q₀ : 0 < Real.sin ((q₀ : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi
          (mul_pos (by exact_mod_cast (show 0 < q₀ by omega)) hθ_pos)
          (by have : (q₀ : ℝ) < r := by exact_mod_cast hq₀_lt
              calc (q₀ : ℝ) * θ < (r : ℝ) * θ := mul_lt_mul_of_pos_right this hθ_pos
                _ = Real.pi := by simp [θ, mul_div_cancel₀ _ hr_pos.ne'])
        have hgt : -1 < M.geometricForm τ αi := by
          rw [hτ_eq, hρ_Bi]
          have h1 : s < s * uδ / Real.sin θ := by
            rw [lt_div_iff₀ hsinθ_pos]; nlinarith only [hs_pos, huδ_pos]
          have h2 : -Real.cos (ψ + (q₀ : ℝ) * θ) <
              -c * Real.cos ((q₀ : ℝ) * θ) + (s * uδ / Real.sin θ) * Real.sin ((q₀ : ℝ) * θ) := by
            rw [Real.cos_add]; nlinarith only [h1, hsin_q₀]
          linarith [Real.cos_le_one (ψ + (q₀ : ℝ) * θ)]
        linarith
      have hcosθ_pos : 0 < Real.cos θ := by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        have hθ3 : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      by_cases hδ_le : M.geometricForm δ αi ≤ -1
      · -- Branch 1: `B(δ, αi) ≤ -1` ⇒ every `q ∈ [1, r-1]` has `B(ρ q, s_i αj) ≤ -1`
        refine Finset.card_le_card fun q hq ↦ ?_
        obtain ⟨hqI, -⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqk, hqr⟩ := Finset.mem_Icc.mp hqI
        refine Finset.mem_filter.mpr ⟨hqI, ?_⟩
        rw [hρ_Bsi]
        have hg1 : (1 - 2 * c ^ 2) * Real.cos θ +
            (2 * c * s * uδ / Real.sin θ) * Real.sin θ ≤ -1 := by
          have hval : (1 - 2 * c ^ 2) * Real.cos θ +
              (2 * c * s * uδ / Real.sin θ) * Real.sin θ =
              (1 - 4 * c ^ 2) * Real.cos θ + 2 * c * M.geometricForm δ αi := by
            rw [hBδi_eq]; field_simp [hsinθ_pos.ne']; ring
          have hc2 : 1 / 2 ≤ c ^ 2 := by
            have : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
              rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith only [hc_ge, this, Real.sqrt_nonneg 2]
          nlinarith only [hval, hc2, hcosθ_pos, hc_ge, hsq2_lb, hδ_le]
        have hgrm1 : (1 - 2 * c ^ 2) * Real.cos (((r - 1 : ℕ) : ℝ) * θ) +
            (2 * c * s * uδ / Real.sin θ) * Real.sin (((r - 1 : ℕ) : ℝ) * θ) ≤ -1 := by
          rw [← hρ_Bsi (r - 1), hρ_last, hBsi, hBδj]
          nlinarith only [hcosθ_pos, hc_ge, hsq2_lb, hδ_le]
        exact sinusoidal_le_neg_one_of_endpoints
          (by have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
              simpa only [one_mul] using mul_le_mul_of_nonneg_right h1q hθ_pos.le)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hqr) hθ_pos.le)
          (by rw [Nat.cast_sub (by omega : 1 ≤ r), sub_mul,
                show (r : ℝ) * θ = Real.pi by simp [θ, mul_div_cancel₀ _ hr_pos.ne'], Nat.cast_one,
                one_mul]; linarith)
          hg1 hgrm1
      · -- Branch 2: `-1 < B(δ, αi) < 1` ⇒ Lorentzian descent + 1D dihedral interval comparison
        push Not at hδ_le
        have hδ_lt1 : M.geometricForm δ αi < 1 :=
          cs.geometricForm_lt_one_of_mem_rootInversions hw (by simp) hδ_inv
        have hδ_i_abs : |M.geometricForm δ αi| < 1 := abs_lt.mpr ⟨hδ_le, hδ_lt1⟩
        have hδ_j_abs : |M.geometricForm δ αj| < 1 := by
          rw [hBδj, abs_neg, abs_of_pos hcosθ_pos]
          simpa [Real.cos_zero] using
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, by
              have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
              have : θ ≤ Real.pi / 3 :=
                div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
              linarith⟩ hθ_pos
        have hδ_u : M.geometricForm δ αi + c * M.geometricForm δ αj < 0 := by
          have : M.geometricForm δ αi + c * M.geometricForm δ αj = s * uδ := by
            simp only [uδ]; exact (mul_div_cancel₀ _ hs_pos.ne').symm
          rw [this]; exact mul_neg_of_pos_of_neg hs_pos (by linarith)
        have hδ_y : M.geometricForm δ αj + c * M.geometricForm δ αi < 0 := by
          have : M.geometricForm δ αj + c * M.geometricForm δ αi =
              -s ^ 2 * Real.cos θ + c * s * uδ := by
            rw [hBδi_eq, hBδj]; linear_combination Real.cos θ * hcs
          have h1 : 0 < s ^ 2 * Real.cos θ := mul_pos (sq_pos_of_pos hs_pos) hcosθ_pos
          have h2 : c * s * uδ < 0 := mul_neg_of_pos_of_neg (mul_pos hc_pos hs_pos) (by linarith)
          linarith
        have hM := cs.lorentzian_descent_bound hij hm4 hw hαiU hαjU hLor hδ_inv hδU
          hδ_i_abs hδ_j_abs hδ_u hδ_y
        set φ₀ := Real.arccos (-M.geometricForm δ αi)
        have hφ0 : 0 < φ₀ := by
          rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) (by linarith) le_rfl
        have hφpi : φ₀ < Real.pi := by
          rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl (by linarith) (by linarith)
        have hcosφ₀ : Real.cos φ₀ = -M.geometricForm δ αi :=
          Real.cos_arccos (by linarith) (by linarith)
        have harc_j : Real.arccos (-M.geometricForm δ αj) = θ := by
          rw [hBδj, neg_neg, Real.arccos_cos hθ_pos.le (by
            have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
            have : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
            linarith)]
        rw [harc_j] at hM
        have hB₀_eq : (Real.cos φ₀ + c * Real.cos θ) / Real.sin θ = -(s * uδ / Real.sin θ) := by
          rw [hcosφ₀, hBδi_eq]; ring
        have hB_gt : s < (Real.cos φ₀ + c * Real.cos θ) / Real.sin θ := by
          rw [hB₀_eq, lt_neg, div_lt_iff₀ hsinθ_pos]; nlinarith only [hs_pos, huδ_neg]
        have h1D := dihedral_interval_card_le hm4 heven hr3 hφ0 hφpi hM hB_gt hk1
        have hL_eq' : ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦ M.geometricForm (ρ q) αi ≤ -1) =
            (Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
              -(c * Real.cos ((q : ℝ) * θ) +
                ((Real.cos φ₀ + c * Real.cos θ) / Real.sin θ) * Real.sin ((q : ℝ) * θ)) ≤ -1 := by
          ext q; simp only [Finset.mem_filter, hρ_Bi, hB₀_eq]; ring_nf
        have hR_eq' : ((Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
              M.geometricForm (ρ q) siαj ≤ -1) =
            (Finset.Icc k_w (r - 1)).filter fun q : ℕ ↦
              -((2 * c ^ 2 - 1) * Real.cos ((q : ℝ) * θ) +
                2 * c * ((Real.cos φ₀ + c * Real.cos θ) / Real.sin θ) *
                  Real.sin ((q : ℝ) * θ)) ≤ -1 := by
          ext q; simp only [Finset.mem_filter, hρ_Bsi, hB₀_eq]; ring_nf
        rw [hL_eq', hR_eq']; exact h1D
  · -- Case 2: Degenerate PSD (`B(v₃, v₃) = 0`)
    have hpsd_form : ∀ v ∈ U,
        M.geometricForm v v = M.geometricForm v e₁ ^ 2 + M.geometricForm v e₂ ^ 2 := fun v hv ↦ by
      obtain ⟨t, ht⟩ := hdecomp v hv
      conv_lhs => rw [ht]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hBe11, hBe22, hBe12, M.geometricForm_comm e₂ e₁, hBv31, hBv32,
        M.geometricForm_comm e₁ v₃, M.geometricForm_comm e₂ v₃, hzero]; ring
    have hwinv_αj : 0 < cs.geometricRepresentation w⁻¹ αj := (cs.mem_posGeometricRoots.mp
      ((cs.posSubRoots_map_conj_of_minRightCosetReps (v := w⁻¹) (by simpa using hw)).1 αj
        ⟨cs.single_mem_posGeometricRoots j, by
          rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic (by simp)⟩)).2
    let f (γ : B →₀ ℝ) : B →₀ ℝ := (2 * c) • γ - αj
    refine Set.ncard_le_ncard_of_injOn f (fun γ ⟨hγinv, hγU, hγi⟩ ↦ ?_)
      (fun γ₁ _ γ₂ _ heq ↦ ?_) ((cs.finite_rootInversions w).subset fun _ h ↦ h.1)
    · have hγpos := cs.rootInversions_subset_posGeometricRoots w hγinv
      have hγ_self := cs.geometricForm_self_of_mem_geometricRoots
        (cs.mem_posGeometricRoots.mp hγpos).1
      have hform := hpsd_form γ hγU
      have hγ_e1 : M.geometricForm γ e₁ = -1 := by
        nlinarith only [hγ_self, hform, hγi, sq_nonneg (M.geometricForm γ e₂)]
      have hγ_e2 : M.geometricForm γ e₂ = 0 := by
        nlinarith only [hγ_self, hform, hγ_e1]
      have hγ_j : M.geometricForm γ αj = c := by
        have : s * M.geometricForm γ e₂ = M.geometricForm γ αj + c * M.geometricForm γ e₁ := by
          simp only [e₂, map_smul, map_add, smul_eq_mul]; field_simp [hs_pos.ne']
        rw [hγ_e2, mul_zero, hγ_e1] at this; linarith
      have hf_eq : f γ = -cs.geometricRepresentation (cs.reflectionOfPosRoot ⟨γ, hγpos⟩).1 αj := by
        rw [cs.geometricRepresentation_reflectionOfPosRoot_apply, hγ_j]; simp only [f]; module
      have hf_rt : f γ ∈ cs.geometricRoots := by
        rw [hf_eq, cs.neg_mem_geometricRoots_iff]
        exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr
          (cs.single_mem_geometricRoots j)
      have hf_pos : f γ ∈ cs.posGeometricRoots := cs.mem_posGeometricRoots.mpr ⟨hf_rt, by
        rcases cs.pos_or_neg_of_mem_geometricRoots hf_rt with hp | hn
        · exact hp
        · exfalso
          have hαj_sum : αj = (-f γ) + (2 * c) • γ := by simp only [f]; module
          have hsupp : ∀ k : B, k ≠ j → γ k = 0 := fun k hkj ↦ by
            have hk := congrArg (fun v : B →₀ ℝ ↦ v k) hαj_sum
            simp only [αj, Finsupp.single_eq_of_ne hkj, Finsupp.add_apply, Finsupp.neg_apply,
              Finsupp.smul_apply, smul_eq_mul] at hk
            have h1 : 0 ≤ -(f γ) k := (neg_pos.mpr hn).le k
            have h2 : 0 ≤ γ k := (cs.mem_posGeometricRoots.mp hγpos).2.le k
            nlinarith only [hk, h1, h2, hc_pos]
          have hγ_eq : γ = γ j • αj := by
            ext k; by_cases hkj : k = j
            · subst hkj; simp [αj]
            · simp [αj, Finsupp.single_eq_of_ne hkj, hsupp k hkj]
          exact hP_disj γ hγinv
            (hγ_eq ▸ P.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))⟩
      have hf_inv : f γ ∈ cs.rootInversions w := cs.mem_rootInversions.mpr ⟨hf_pos,
        cs.mem_negGeometricRoots.mpr
          ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hf_rt, by
            rw [show f γ = (2 * c) • γ - αj from rfl, map_sub, map_smul, sub_eq_add_neg]
            exact add_neg (smul_neg_of_pos_of_neg (by linarith)
              (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγinv).2).2)
              (neg_lt_zero.mpr hwinv_αj)⟩⟩
      refine ⟨hf_inv, U.sub_mem (U.smul_mem _ hγU) hαjU, ?_⟩
      simp only [f, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBsi, hγ_j, hBjj, hBji, hγ_e1]
      nlinarith only [sq_nonneg c]
    · have h1 : (2 * c) • γ₁ = (2 * c) • γ₂ := by
        have := congrArg (· + αj) heq; simpa [f] using this
      exact smul_right_injective (B →₀ ℝ) (by linarith : (2 * c : ℝ) ≠ 0) h1
  · -- Case 1: `B(v₃, v₃) > 0` — impossible
    exfalso; nlinarith only [hBτ₀_self, hBτ₀_id, hτ₀_i, sq_nonneg (M.geometricForm τ₀ e₂), hpos]

/-- **Even-order simple-reflection comparison**: for `i ≠ j`, `4 ≤ M i j` even, and
`w ∈ cs.minRightCosetReps (cs.parabolic {i, j})`,
`|{τ ∈ cs.rootInversions w | M.geometricForm τ α_i ≤ -1}| ≤
 |{τ ∈ cs.rootInversions w | M.geometricForm τ (s_i α_j) ≤ -1}|`. -/
theorem ncard_le_neg_one_le_simple_reflection_of_even {i j : B} (hij : i ≠ j)
    (hm4 : 4 ≤ M i j) (heven : Even (M i j)) {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B))) :
    ({τ ∈ cs.rootInversions w | M.geometricForm τ (Finsupp.single i 1) ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w |
        M.geometricForm τ
          (cs.geometricRepresentation (cs.simple i) (Finsupp.single j 1)) ≤ -1}).ncard := by
  classical
  set αi : B →₀ ℝ := Finsupp.single i 1; set αj : B →₀ ℝ := Finsupp.single j 1
  set siαj : B →₀ ℝ := cs.geometricRepresentation (cs.simple i) αj
  set P : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ ({αi, αj} : Set (B →₀ ℝ))
  set S₀ : Set (B →₀ ℝ) := {τ ∈ cs.rootInversions w | M.geometricForm τ αi ≤ -1}
  set S₁ : Set (B →₀ ℝ) := {τ ∈ cs.rootInversions w | M.geometricForm τ siαj ≤ -1}
  have hS₀_fin : S₀.Finite := (cs.finite_rootInversions w).subset fun _ h ↦ h.1
  have hS₁_fin : S₁.Finite := (cs.finite_rootInversions w).subset fun _ h ↦ h.1
  have hP_disj : ∀ γ ∈ cs.rootInversions w, γ ∉ P := fun γ hγinv hγP ↦ by
    have hmax := cs.isMaxDihedralReflectionSubgroup_parabolic_pair hij
    have hsp := (cs.isMaxDihedralReflectionSubgroup_iff_posSubRoots_eq_span hmax.1).mp hmax
    rw [cs.canonicalSimpleRoots_parabolic, Set.image_pair] at hsp
    exact cs.not_mem_rootInversions_of_mem_posSubRoots hw
      (hsp.symm ▸ ⟨cs.rootInversions_subset_posGeometricRoots w hγinv, hγP⟩) hγinv
  rw [Set.ncard_eq_toFinset_card S₀ hS₀_fin, Set.ncard_eq_toFinset_card S₁ hS₁_fin]
  let φ : (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) := fun τ ↦ P ⊔ Submodule.span ℝ ({τ} : Set (B →₀ ℝ))
  refine card_le_of_fiber_partition (F := hS₀_fin.toFinset) (G := hS₁_fin.toFinset)
    φ (fun U ↦ (U : Set (B →₀ ℝ)))
    (fun x _ ↦ Submodule.mem_sup_right (Submodule.subset_span rfl)) ?_ ?_
  · intro U₁ hU₁ U₂ hU₂ hne x hx hx1 hx2
    obtain ⟨τ₁, -, rfl⟩ := Finset.mem_image.mp hU₁
    obtain ⟨τ₂, -, rfl⟩ := Finset.mem_image.mp hU₂
    have hxinv : x ∈ cs.rootInversions w := (Finset.mem_union.mp hx).elim
      (fun h ↦ (hS₀_fin.mem_toFinset.mp h).1) (fun h ↦ (hS₁_fin.mem_toFinset.mp h).1)
    exact hne ((span_insert_eq_of_mem_not_mem hx1 (hP_disj x hxinv)).trans
      (span_insert_eq_of_mem_not_mem hx2 (hP_disj x hxinv)).symm)
  · intro U hU
    obtain ⟨τ₀, hτ₀_sdiff, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hτ₀_S0, hτ₀_nS1⟩ := Finset.mem_sdiff.mp hτ₀_sdiff
    obtain ⟨hτ₀_inv, hτ₀_i⟩ := hS₀_fin.mem_toFinset.mp hτ₀_S0
    have hτ₀_si : -1 < M.geometricForm τ₀ siαj := by
      by_contra hle; push Not at hle; exact hτ₀_nS1 (hS₁_fin.mem_toFinset.mpr ⟨hτ₀_inv, hle⟩)
    have hsub := cs.ncard_le_neg_one_subspace_of_even hij hm4 heven hw hτ₀_inv hτ₀_i hτ₀_si
    have hL : (hS₀_fin.toFinset.filter (· ∈ (φ τ₀ : Set (B →₀ ℝ)))).card =
        ({τ ∈ cs.rootInversions w | τ ∈ φ τ₀ ∧ M.geometricForm τ αi ≤ -1}).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [S₀, Set.Finite.mem_toFinset]; tauto
    have hR : (hS₁_fin.toFinset.filter (· ∈ (φ τ₀ : Set (B →₀ ℝ)))).card =
        ({τ ∈ cs.rootInversions w | τ ∈ φ τ₀ ∧ M.geometricForm τ siαj ≤ -1}).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [S₁, Set.Finite.mem_toFinset]; tauto
    rw [hL, hR]; exact hsub

end EvenDihedralComparison

section Bipodality

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Part 4: Bipodality of dominance depth and `m`-small roots (`thm:Dyer`) -/

/-- Bipodality for finite maximal dihedral reflection subgroups: if `H` is a finite maximal
dihedral reflection subgroup, `α ∈ cs.canonicalSimpleRoots H`, and
`β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H`, then `cs.domDepth α ≤ cs.domDepth β`. -/
theorem domDepth_le_of_isMaxDihedral_finite {H : Subgroup W}
    (hH : cs.IsMaxDihedralReflectionSubgroup H) (hfin : (H : Set W).Finite) {α β : B →₀ ℝ}
    (hα : α ∈ cs.canonicalSimpleRoots H)
    (hβ : β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H) :
    cs.domDepth α ≤ cs.domDepth β := by
  obtain ⟨i₀, j₀, v, hij₀, hm₀, hv, -, hΔH, hposH⟩ :=
    cs.exists_conj_parabolic_of_isMaxDihedral_finite hH hfin
  obtain ⟨i, j, hij, hm, hv_min, hα_eq, hΔ, hpos⟩ :
      ∃ i j : B, i ≠ j ∧ M i j ≠ 0 ∧
        v⁻¹ ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B)) ∧
        cs.geometricRepresentation v (Finsupp.single i 1) = α ∧
        cs.canonicalSimpleRoots H =
          {cs.geometricRepresentation v (Finsupp.single i 1),
           cs.geometricRepresentation v (Finsupp.single j 1)} ∧
        cs.posSubRoots H =
          cs.geometricRepresentation v '' cs.posSubRoots (cs.parabolic ({i, j} : Set B)) := by
    rcases (hΔH ▸ hα : α ∈ ({cs.geometricRepresentation v (Finsupp.single i₀ 1),
        cs.geometricRepresentation v (Finsupp.single j₀ 1)} : Set (B →₀ ℝ))) with h | h
    · exact ⟨i₀, j₀, hij₀, hm₀, hv, h.symm, hΔH, hposH⟩
    · exact ⟨j₀, i₀, hij₀.symm, by rwa [M.symmetric], by rwa [Set.pair_comm], h.symm,
        by rw [hΔH, Set.pair_comm], by rw [Set.pair_comm, hposH]⟩
  obtain ⟨γ, hγP, rfl⟩ := hpos ▸ hβ.1
  have hγ_not : γ ∉ ({Finsupp.single i 1, Finsupp.single j 1} : Set (B →₀ ℝ)) := by
    rintro (rfl | rfl) <;> exact hβ.2 (hΔ.symm ▸ by simp)
  have hα_dep := (cs.domDepth_geometricRepresentation_eq_ncard_le_neg_one hij hm hv_min
    (γ := Finsupp.single i 1) ⟨cs.single_mem_posGeometricRoots i, by
      rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic (by simp)⟩).2
  have hβ_dep := (cs.domDepth_geometricRepresentation_eq_ncard_le_neg_one hij hm hv_min hγP).2
  rw [inv_inv, hα_eq] at hα_dep; rw [inv_inv] at hβ_dep
  rw [hα_dep, hβ_dep]
  have hpar := cs.ncard_le_neg_one_le_of_odd_or_even_index hij hm hv_min
  rcases Nat.even_or_odd (M i j) with heven | hodd
  · have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
    by_cases hm_eq2 : M i j = 2
    · exfalso
      have hBij0 : |M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1)| < 1 := by
        rw [M.geometricForm_single_single, hm_eq2, Nat.cast_ofNat, Real.cos_pi_div_two]; norm_num
      obtain ⟨r, δ, hr2, -, hΔD, hBδ, -, hρ_ex⟩ :=
        cs.exists_finite_dihedral_basis_of_single (k := i) (cs.single_mem_posGeometricRoots j) hBij0
      have hD_eq : cs.maxDihedralSubgroup (Finsupp.single i 1) (Finsupp.single j 1) =
          cs.parabolic ({i, j} : Set B) := by
        have hmax := cs.isMaxDihedralReflectionSubgroup_parabolic_pair hij
        exact (cs.eq_maxDihedralSubgroup_of_isMaxDihedral hmax
          ⟨cs.single_mem_posGeometricRoots i, by
            rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic (by simp)⟩
          ⟨cs.single_mem_posGeometricRoots j, by
            rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic (by simp)⟩
          (fun h ↦ hij (by
            have := congrArg (fun f : B →₀ ℝ ↦ f i) h
            simp [Finsupp.single_eq_of_ne hij] at this))).symm
      have hδ_eq : δ = Finsupp.single j 1 := by
        have hcanP := cs.canonicalSimpleRoots_parabolic ({i, j} : Set B)
        rw [Set.image_pair, ← hD_eq, hΔD] at hcanP
        have hj_mem : Finsupp.single j (1 : ℝ) ∈ ({Finsupp.single i 1, δ} : Set (B →₀ ℝ)) := by
          rw [hcanP]; simp
        rcases hj_mem with hji | hδj
        · exfalso; exact hij (by
            have := congrArg (fun f : B →₀ ℝ ↦ f i) hji; simp [Finsupp.single_eq_of_ne hij] at this)
        · exact hδj.symm
      have hr_eq2 : r = 2 := by
        rw [hδ_eq, M.geometricForm_single_single, hm_eq2, Nat.cast_ofNat, Real.cos_pi_div_two,
          neg_zero] at hBδ
        have hcos0 : Real.cos (Real.pi / (r : ℝ)) = Real.cos (Real.pi / 2) := by
          rw [Real.cos_pi_div_two]; linarith
        have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        have hdiv : Real.pi / (r : ℝ) = Real.pi / 2 := Real.strictAntiOn_cos.injOn
          ⟨(div_pos Real.pi_pos hr_pos).le, by
            have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
            have := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) this
            linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos0
        have : (r : ℝ) = 2 := by
          have := congrArg (fun x ↦ Real.pi / x) hdiv
          field_simp [Real.pi_pos.ne', hr_pos.ne'] at this; linarith
        exact_mod_cast this
      obtain ⟨q, hqlt, hγ_eq⟩ := hρ_ex γ (hD_eq.symm ▸ hγP)
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · exact hγ_not (Or.inl (by
          rw [hγ_eq, hr_eq2]; simp [Real.sin_pi_div_two]))
      · exact hγ_not (Or.inr (by
          rw [hγ_eq, hr_eq2, hδ_eq]; simp [Real.sin_pi_div_two, show (1 + 1 : ℕ) = 2 from rfl,
            show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]))
    · have hm4 : 4 ≤ M i j := by obtain ⟨k, hk⟩ := heven; omega
      rcases hpar.2 heven γ ⟨hγP, hγ_not⟩ with h | h
      · exact h
      · exact (cs.ncard_le_neg_one_le_simple_reflection_of_even hij hm4 heven hv_min).trans h
  · exact hpar.1 hodd γ ⟨hγP, hγ_not⟩

/-- **Dyer (2022) dominance-depth bipodality**: for every maximal dihedral reflection subgroup `H`
(finite or infinite) of an arbitrary Coxeter system `cs`, every canonical simple root
`α ∈ cs.canonicalSimpleRoots H`, and every non-simple positive root
`β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H`, `cs.domDepth α ≤ cs.domDepth β`. -/
theorem domDepth_le_of_isMaxDihedral {H : Subgroup W}
    (hH : cs.IsMaxDihedralReflectionSubgroup H) {α β : B →₀ ℝ}
    (hα : α ∈ cs.canonicalSimpleRoots H)
    (hβ : β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H) :
    cs.domDepth α ≤ cs.domDepth β := by
  by_cases hfin : (H : Set W).Finite
  · exact cs.domDepth_le_of_isMaxDihedral_finite hH hfin hα hβ
  · exact cs.domDepth_le_of_isMaxDihedral_infinite hH hfin hα hβ

/-- A subset `A` of positive geometric roots is **bipodal** if whenever `A` contains a non-simple
positive root `β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H` of a maximal dihedral reflection
subgroup `H`, it contains both canonical simple roots `cs.canonicalSimpleRoots H`. -/
def IsBipodal (A : Set (B →₀ ℝ)) : Prop :=
  A ⊆ cs.posGeometricRoots ∧
    ∀ H : Subgroup W, cs.IsMaxDihedralReflectionSubgroup H →
      ∀ β ∈ A, β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H →
        cs.canonicalSimpleRoots H ⊆ A

theorem isBipodal_def (A : Set (B →₀ ℝ)) :
    cs.IsBipodal A ↔
      A ⊆ cs.posGeometricRoots ∧
        ∀ H : Subgroup W, cs.IsMaxDihedralReflectionSubgroup H →
          ∀ β ∈ A, β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H →
            cs.canonicalSimpleRoots H ⊆ A := Iff.rfl

@[simp, grind =]
theorem isBipodal_iff {A : Set (B →₀ ℝ)} :
    cs.IsBipodal A ↔
      A ⊆ cs.posGeometricRoots ∧
        ∀ H : Subgroup W, cs.IsMaxDihedralReflectionSubgroup H →
          ∀ β ∈ A, β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H →
            cs.canonicalSimpleRoots H ⊆ A := Iff.rfl

theorem isBipodal_empty : cs.IsBipodal ∅ :=
  ⟨Set.empty_subset _, fun _ _ _ h ↦ h.elim⟩

theorem isBipodal_posGeometricRoots : cs.IsBipodal cs.posGeometricRoots :=
  ⟨Set.Subset.rfl, fun H _ _ _ _ ↦ cs.canonicalSimpleRoots_subset_posGeometricRoots H⟩

theorem isBipodal_sInter {S : Set (Set (B →₀ ℝ))} (hS : S.Nonempty)
    (h : ∀ A ∈ S, cs.IsBipodal A) : cs.IsBipodal (⋂₀ S) := by
  obtain ⟨A₀, hA₀⟩ := hS
  refine ⟨fun x hx ↦ (h A₀ hA₀).1 (hx A₀ hA₀),
    fun H hH β hβ hβH α hα A hA ↦ (h A hA).2 H hH β (hβ A hA) hβH hα⟩

theorem isBipodal_iInter {ι : Sort*} [Nonempty ι] {f : ι → Set (B →₀ ℝ)}
    (h : ∀ i, cs.IsBipodal (f i)) : cs.IsBipodal (⋂ i, f i) := by
  inhabit ι
  refine ⟨fun x hx ↦ (h default).1 (Set.mem_iInter.mp hx default),
    fun H hH β hβ hβH α hα ↦ Set.mem_iInter.mpr fun i ↦
      (h i).2 H hH β (Set.mem_iInter.mp hβ i) hβH hα⟩

theorem isBipodal_sUnion {S : Set (Set (B →₀ ℝ))} (h : ∀ A ∈ S, cs.IsBipodal A) :
    cs.IsBipodal (⋃₀ S) :=
  ⟨Set.sUnion_subset fun A hA ↦ (h A hA).1, fun H hH β hβ hβH α hα ↦ by
    obtain ⟨A, hA, hβA⟩ := Set.mem_sUnion.mp hβ
    exact Set.mem_sUnion.mpr ⟨A, hA, (h A hA).2 H hH β hβA hβH hα⟩⟩

theorem isBipodal_iUnion {ι : Sort*} {f : ι → Set (B →₀ ℝ)} (h : ∀ i, cs.IsBipodal (f i)) :
    cs.IsBipodal (⋃ i, f i) :=
  ⟨Set.iUnion_subset fun i ↦ (h i).1, fun H hH β hβ hβH α hα ↦ by
    obtain ⟨i, hβi⟩ := Set.mem_iUnion.mp hβ
    exact Set.mem_iUnion.mpr ⟨i, (h i).2 H hH β hβi hβH hα⟩⟩

/-- **Bipodality of `m`-small roots** (Dyer 2022; `thm:Dyer`): for every `m : ℕ`, the set
`cs.smallRoots m` of `m`-small roots of an arbitrary Coxeter system `cs` is bipodal. -/
theorem isBipodal_smallRoots (m : ℕ) : cs.IsBipodal (cs.smallRoots m) := by
  refine ⟨fun β hβ ↦ (cs.mem_smallRoots.mp hβ).1, fun H hH β hβ hβH α hα ↦ ?_⟩
  exact cs.mem_smallRoots.mpr ⟨cs.canonicalSimpleRoots_subset_posGeometricRoots H hα,
    (cs.domDepth_le_of_isMaxDihedral hH hα hβH).trans (cs.mem_smallRoots.mp hβ).2⟩

end Bipodality

/-! ### Part 5: Non-vacuity witnesses (`I₂(∞)`, `I₂(4)`, and `B₃`) -/

section Witnesses

/-- Non-vacuity witness on the infinite dihedral Coxeter group `I₂(∞)`: `⊤` is an infinite maximal
dihedral reflection subgroup with non-simple root `s_0(α_1)` whose dominance depth dominates
`α_0`, and `smallRoots 0` is bipodal. -/
theorem smallRootBipodality_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let β := cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1)
    cs.IsMaxDihedralReflectionSubgroup ⊤ ∧
      β ∈ cs.posSubRoots ⊤ \ cs.canonicalSimpleRoots ⊤ ∧
      cs.domDepth (Finsupp.single 0 1) ≤ cs.domDepth β ∧
      cs.IsBipodal (cs.smallRoots 0) := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have htop : (⊤ : Subgroup _) = cs.parabolic ({(0 : Fin 2), 1} : Set (Fin 2)) := by
    rw [show ({(0 : Fin 2), 1} : Set (Fin 2)) = Set.univ from by ext x; fin_cases x <;> simp,
      cs.parabolic_univ]
  have hH : cs.IsMaxDihedralReflectionSubgroup ⊤ :=
    htop ▸ cs.isMaxDihedralReflectionSubgroup_parabolic_pair (by decide : (0 : Fin 2) ≠ 1)
  have hβ_pos : cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1) ∈
      cs.posGeometricRoots := by
    rw [cs.geometricRepresentation_simple]
    exact ((cs.bijOn_simple_posGeometricRoots_sdiff 0).mapsTo ⟨cs.single_mem_posGeometricRoots 1,
      fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 0) (Set.mem_singleton_iff.mp h)
        norm_num at this⟩).1
  have hβ_not : cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1) ∉
      cs.canonicalSimpleRoots ⊤ := by
    rw [htop, cs.canonicalSimpleRoots_parabolic, Set.image_pair]
    rintro (h | h)
    · have := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 1) h
      simp [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply] at this
    · have := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 0) h
      simp [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
        CoxeterMatrix.geometricForm_single_single] at this
  have hα0 : Finsupp.single (0 : Fin 2) 1 ∈ cs.canonicalSimpleRoots ⊤ := by
    rw [htop, cs.canonicalSimpleRoots_parabolic]; exact ⟨0, by simp, rfl⟩
  have hβ_mem : cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1) ∈
      cs.posSubRoots ⊤ \ cs.canonicalSimpleRoots ⊤ := ⟨⟨hβ_pos, Subgroup.mem_top _⟩, hβ_not⟩
  exact ⟨hH, hβ_mem, cs.domDepth_le_of_isMaxDihedral hH hα0 hβ_mem, cs.isBipodal_smallRoots 0⟩

/-- Non-vacuity witness for even-order finite dihedral bipodality and the even-order simple
reflection comparison:
1. On `I₂(4) = CoxeterMatrix.I 2` (`M 0 1 = 4`), `⊤` is a finite maximal dihedral reflection
   subgroup with non-simple root `s_0(α_1)` satisfying `domDepth_le_of_isMaxDihedral_finite` and
   `isBipodal_smallRoots 0`.
2. On `B₃ = CoxeterMatrix.B 3` (`M 1 2 = 4`), `w = cs.simple 0 ≠ 1` is a nontrivial minimal right
   coset representative of `cs.parabolic {1, 2}` exercising
   `ncard_le_neg_one_le_simple_reflection_of_even`. -/
theorem smallRootBipodality_evenDihedral_witness :
    (let cs := (CoxeterMatrix.I 2).toCoxeterSystem
     let β := cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1)
     cs.IsMaxDihedralReflectionSubgroup ⊤ ∧
       ((⊤ : Subgroup (CoxeterMatrix.I 2).Group) : Set (CoxeterMatrix.I 2).Group).Finite ∧
       β ∈ cs.posSubRoots ⊤ \ cs.canonicalSimpleRoots ⊤ ∧
       cs.domDepth (Finsupp.single 0 1) ≤ cs.domDepth β ∧
       cs.IsBipodal (cs.smallRoots 0)) ∧
    (let cs := (CoxeterMatrix.B 3).toCoxeterSystem
     let w := cs.simple (0 : Fin 3)
     w ≠ 1 ∧
       w ∈ cs.minRightCosetReps (cs.parabolic ({(1 : Fin 3), 2} : Set (Fin 3))) ∧
       ({τ ∈ cs.rootInversions w |
           (CoxeterMatrix.B 3).geometricForm τ (Finsupp.single 1 1) ≤ -1}).ncard ≤
         ({τ ∈ cs.rootInversions w |
           (CoxeterMatrix.B 3).geometricForm τ
             (cs.geometricRepresentation (cs.simple 1) (Finsupp.single 2 1)) ≤ -1}).ncard) := by
  constructor
  · let cs := (CoxeterMatrix.I 2).toCoxeterSystem
    have htop : (⊤ : Subgroup _) = cs.parabolic ({(0 : Fin 2), 1} : Set (Fin 2)) := by
      rw [show ({(0 : Fin 2), 1} : Set (Fin 2)) = Set.univ from by ext x; fin_cases x <;> simp,
        cs.parabolic_univ]
    have hH : cs.IsMaxDihedralReflectionSubgroup ⊤ :=
      htop ▸ cs.isMaxDihedralReflectionSubgroup_parabolic_pair (by decide : (0 : Fin 2) ≠ 1)
    have hfin : ((⊤ : Subgroup (CoxeterMatrix.I 2).Group) :
        Set (CoxeterMatrix.I 2).Group).Finite := by
      have := cs.finite_dihedral; exact Set.toFinite _
    have hβ_pos : cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1) ∈
        cs.posGeometricRoots := by
      rw [cs.geometricRepresentation_simple]
      exact ((cs.bijOn_simple_posGeometricRoots_sdiff 0).mapsTo ⟨cs.single_mem_posGeometricRoots 1,
        fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 0) (Set.mem_singleton_iff.mp h)
          norm_num at this⟩).1
    have hβ_not : cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1) ∉
        cs.canonicalSimpleRoots ⊤ := by
      rw [htop, cs.canonicalSimpleRoots_parabolic, Set.image_pair]
      rintro (h | h)
      · have := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 1) h
        rw [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply] at this
        simp at this
      · have := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 0) h
        rw [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
          CoxeterMatrix.geometricForm_single_single] at this
        have hM01 : (CoxeterMatrix.I 2) 0 1 = 4 := by decide
        simp only [hM01, Nat.cast_ofNat, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at this
        norm_num at this
    have hα0 : Finsupp.single (0 : Fin 2) 1 ∈ cs.canonicalSimpleRoots ⊤ := by
      rw [htop, cs.canonicalSimpleRoots_parabolic]; exact ⟨0, by simp, rfl⟩
    have hβ_mem : cs.geometricRepresentation (cs.simple (0 : Fin 2)) (Finsupp.single 1 1) ∈
        cs.posSubRoots ⊤ \ cs.canonicalSimpleRoots ⊤ := ⟨⟨hβ_pos, Subgroup.mem_top _⟩, hβ_not⟩
    exact ⟨hH, hfin, hβ_mem, cs.domDepth_le_of_isMaxDihedral_finite hH hfin hα0 hβ_mem,
      cs.isBipodal_smallRoots 0⟩
  · let cs := (CoxeterMatrix.B 3).toCoxeterSystem
    have hw_min : cs.simple (0 : Fin 3) ∈
        cs.minRightCosetReps (cs.parabolic ({(1 : Fin 3), 2} : Set (Fin 3))) := by
      rw [cs.mem_minRightCosetReps]
      refine Set.eq_empty_of_forall_notMem fun t ht ↦ ?_
      obtain ⟨ht_left, ht_H⟩ := cs.mem_subLeftInversions.mp ht
      have hts : t = cs.simple 0 := by
        rwa [cs.leftInversions_simple, Set.mem_singleton_iff] at ht_left
      have hα0P : Finsupp.single (0 : Fin 3) 1 ∈
          cs.posSubRoots (cs.parabolic ({1, 2} : Set (Fin 3))) :=
        ⟨cs.single_mem_posGeometricRoots 0, by
          rw [cs.reflectionOfPosRoot_single, ← hts]; exact ht_H⟩
      have hsupp := (cs.mem_posSubRoots_parabolic_iff.mp hα0P).2 0 (by simp)
      simp at hsupp
    have hM12 : (CoxeterMatrix.B 3) 1 2 = 4 := by decide
    exact ⟨cs.simple_ne_one 0, hw_min, cs.ncard_le_neg_one_le_simple_reflection_of_even
      (by decide : (1 : Fin 3) ≠ 2) (by omega) ⟨2, by omega⟩ hw_min⟩

end Witnesses

end CoxeterSystem
