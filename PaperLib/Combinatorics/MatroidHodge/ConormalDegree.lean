module

public import PaperLib.Combinatorics.MatroidHodge.ConormalStar

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inductive Evaluation of Conormal Mixed Intersection Numbers and Kähler Package

Evaluates the top-degree intersection numbers `deg_S(δ^m · γ^{S.dim - m})` on resolved conormal
subdivision fans `S` and packages the full Ardila–Denham–Huh conormal Kähler algebra for every
finite nonempty loopless coloopless matroid:

1. Rank-`1` Bergman star isomorphism `Matroid.bergmanStarRankOneIso` and symmetric left/right
   star transport of `deg_S(x_w · γ^{S.dim - 1})` along `seq.starOrigRay`.
2. Minor-restriction lemmas and strong induction on `|E(N)|` proving
   `deg_S(γ^{S.dim}) = [X^{m+1}] T_N(X, 0)`
   (`Matroid.balancedDeg_conormalGamma_pow_eq_tutteXCoeff`).
3. Truncation reduction yielding `deg_S(δ^m · γ^{S.dim - m}) = [X^{m+1}] T_M(X, 0)` and
   universe-polymorphic packaging `Matroid.exists_conormal_kahler_data`.

## Main declarations
- `Matroid.bergmanStarRankOneIso`, `Matroid.bergmanStarRankOneIso_symm_val`.
- `Matroid.balancedDeg_conormalGamma_pow_eq_tutteXCoeff`.
- `Matroid.balancedDeg_conormalDelta_pow_mul_gamma_eq_tutteXCoeff`.
- `Matroid.exists_conormal_kahler_data`.
-/

@[expose] public section

open BigOperators Finset

namespace Matroid

/-! ### 1. Rank-1 Bergman Star Isomorphism and Left/Right Star Transport -/

section StarTransport

variable {α : Type} [Finite α] [DecidableEq α]

/-- For a rank-`1` proper flat `F` of a loopless matroid `M`, the star of `bergmanFan M` at `F`
is isomorphic to `bergmanFan (M ／ F)`. -/
noncomputable def bergmanStarRankOneIso (M : Matroid α) [M.Loopless]
    (F : BergmanRay M) (hrk : M.rk (F.val : Set α) = 1) :
    let _ : (M ／ (F.val : Set α)).Loopless := contract_loopless_of_isFlat M F.isFlat
    SimplicialFan.FanIso ((bergmanFan M).star F) (bergmanFan (M ／ (F.val : Set α))) :=
  let _ : (M ↾ (F.val : Set α)).Loopless := restr_is_loopless M F.subset_ground
  let _ : (M ／ (F.val : Set α)).Loopless := contract_loopless_of_isFlat M F.isFlat
  have hdim0 : (bergmanFan (M ↾ (F.val : Set α))).dim = 0 := by
    rw [bergmanFan_dim, restrict_rank_eq M, hrk]
  (bergmanFanStarIso M F).trans
    (SimplicialFan.FanIso.prodZeroLeft (bergmanFan (M ↾ (F.val : Set α)))
      (bergmanFan (M ／ (F.val : Set α))) hdim0)

@[simp] lemma bergmanStarRankOneIso_symm_val (M : Matroid α) [M.Loopless]
    (F : BergmanRay M) (hrk : M.rk (F.val : Set α) = 1)
    (K : BergmanRay (M ／ (F.val : Set α))) :
    (((bergmanStarRankOneIso M F hrk).toEquiv.symm K).1 : BergmanRay M).val = F.val ∪ K.val :=
  rfl

private lemma subdivZ_origRay_inl {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (F₁ : BergmanRay M₁) (x : α) :
    subdivZ seq (seq.origRay (Sum.inl F₁)) x = if x ∈ F₁.val then 1 else 0 := by
  rw [subdivZ_eq_add, subdivX_eq_sum_left, subdivY_eq_sum_right]
  have hX : (∑ F : BergmanRay M₁,
      seq.rayCoeff (seq.origRay (Sum.inl F₁)) (Sum.inl F) * (if x ∈ F.val then 1 else 0)) =
      if x ∈ F₁.val then 1 else 0 := by
    rw [Finset.sum_eq_single F₁]
    · rw [seq.rayCoeff_origRay]; simp
    · intro F _ hne
      rw [seq.rayCoeff_origRay]
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ F₁) h
  have hY : (∑ G : BergmanRay M₂,
      seq.rayCoeff (seq.origRay (Sum.inl F₁)) (Sum.inr G) * (if x ∈ G.val then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun G _ ↦ ?_
    rw [seq.rayCoeff_origRay]
    simp
  rw [hX, hY, add_zero]

private lemma subdivZ_origRay_inr {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (G₁ : BergmanRay M₂) (x : α) :
    subdivZ seq (seq.origRay (Sum.inr G₁)) x = if x ∈ G₁.val then 1 else 0 := by
  rw [subdivZ_eq_add, subdivX_eq_sum_left, subdivY_eq_sum_right]
  have hX : (∑ F : BergmanRay M₁,
      seq.rayCoeff (seq.origRay (Sum.inr G₁)) (Sum.inl F) * (if x ∈ F.val then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun F _ ↦ ?_
    rw [seq.rayCoeff_origRay]
    simp
  have hY : (∑ G : BergmanRay M₂,
      seq.rayCoeff (seq.origRay (Sum.inr G₁)) (Sum.inr G) * (if x ∈ G.val then 1 else 0)) =
      if x ∈ G₁.val then 1 else 0 := by
    rw [Finset.sum_eq_single G₁]
    · rw [seq.rayCoeff_origRay]; simp
    · intro G _ hne
      rw [seq.rayCoeff_origRay]
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ G₁) h
  rw [hX, hY, zero_add]

/-- Left star transport: at a rank-`1` flat `F₁` of `M₁` containing `e`, pulling back along
`seq.origRay (Sum.inl F₁)` identifies `deg_S(x_{w₁} · γ^{S.dim - 1})` with
`deg_{S.star w₁}(γ'^{(S.star w₁).dim})` on `(bergmanFan (M₁ ／ F₁)) × (bergmanFan M₂)`. -/
private lemma balancedDeg_rayClass_mul_conormalGamma_pow_left
    {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (e : E) (F₁ : BergmanRay M₁) (hrk₁ : M₁.rk (F₁.val : Set α) = 1)
    {E₁ : Finset α} (hE₁_def : E₁ = E.filter fun x ↦ x ∉ F₁.val) (e₁ : E₁)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (hres : ResolvesOn seq E) (hdim_pos : 1 ≤ S.dim) :
    let _ : (M₁ ／ (F₁.val : Set α)).Loopless := contract_loopless_of_isFlat M₁ F₁.isFlat
    let w₁ : V := seq.origRay (Sum.inl F₁)
    let eL := ((SimplicialFan.prodStarInlIso (bergmanFan M₁) (bergmanFan M₂) F₁).trans
      ((bergmanStarRankOneIso M₁ F₁ hrk₁).prod (SimplicialFan.FanIso.refl (bergmanFan M₂)))).symm
    let seq₁ := (seq.starOrigRay (Sum.inl F₁)).compIsoLeft eL
    ResolvesOn seq₁ E₁ ∧
    S.balancedDeg (isBalanced_conormal seq)
      ⟨S.rayClass w₁ * (conormalGamma seq E e).1 ^ (S.dim - 1), by
        have h1 := SetLike.GradedMul.mul_mem (S.rayClass_mem_one w₁)
          (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e).2 (S.dim - 1))
        rwa [Nat.add_sub_of_le hdim_pos] at h1⟩ =
      (S.star w₁).balancedDeg (isBalanced_conormal seq₁)
        ⟨(conormalGamma seq₁ E₁ e₁).1 ^ (S.star w₁).dim,
          GradedAlgebra.pow_mem_of_mem_one (S.star w₁).piece
            (conormalGamma seq₁ E₁ e₁).2 (S.star w₁).dim⟩ := by
  dsimp only
  let _ : (M₁ ／ (F₁.val : Set α)).Loopless := contract_loopless_of_isFlat M₁ F₁.isFlat
  let w₁ : V := seq.origRay (Sum.inl F₁)
  let eL := ((SimplicialFan.prodStarInlIso (bergmanFan M₁) (bergmanFan M₂) F₁).trans
    ((bergmanStarRankOneIso M₁ F₁ hrk₁).prod (SimplicialFan.FanIso.refl (bergmanFan M₂)))).symm
  let seq₁ := (seq.starOrigRay (Sum.inl F₁)).compIsoLeft eL
  let φ := (bergmanStarRankOneIso M₁ F₁ hrk₁).toEquiv.symm
  have hrc_inl : ∀ (u : S.StarVert w₁) (K : BergmanRay (M₁ ／ (F₁.val : Set α))),
      seq₁.rayCoeff u (Sum.inl K) = seq.rayCoeff u.1 (Sum.inl (φ K).1) := fun u K ↦ by
    simp only [seq₁]
    rw [SimplicialFan.SubdivSeq.rayCoeff_compIsoLeft,
      SimplicialFan.SubdivSeq.starOrigRay_rayCoeff]
    rfl
  have hrc_inr : ∀ (u : S.StarVert w₁) (G : BergmanRay M₂),
      seq₁.rayCoeff u (Sum.inr G) = seq.rayCoeff u.1 (Sum.inr G) := fun u G ↦ by
    simp only [seq₁]
    rw [SimplicialFan.SubdivSeq.rayCoeff_compIsoLeft,
      SimplicialFan.SubdivSeq.starOrigRay_rayCoeff]
    rfl
  have hsubdivZ_eq : ∀ (u : S.StarVert w₁) {x : α}, x ∉ F₁.val →
      subdivZ seq₁ u x = subdivZ seq u.1 x := by
    intro u x hxF
    rw [subdivZ_eq_add, subdivZ_eq_add, subdivX_eq_sum_left, subdivX_eq_sum_left,
      subdivY_eq_sum_right, subdivY_eq_sum_right]
    congr 1
    · have himg_sub : (∑ F : BergmanRay M₁,
          seq.rayCoeff u.1 (Sum.inl F) * (if x ∈ F.val then 1 else 0)) =
          ∑ F ∈ (Finset.univ : Finset (BergmanRay (M₁ ／ (F₁.val : Set α)))).image
            (fun K ↦ (φ K).1),
            seq.rayCoeff u.1 (Sum.inl F) * (if x ∈ F.val then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun F _ hFnot ↦ ?_
        by_cases hEq : F = F₁
        · subst hEq; simp [hxF]
        · have hnot_cone : ({Sum.inl F₁, Sum.inl F} : Finset (BergmanRay M₁ ⊕ BergmanRay M₂)) ∉
              ((bergmanFan M₁).prod (bergmanFan M₂)).cones := by
            intro hcone
            rw [SimplicialFan.mem_prod_cones_iff, SimplicialFan.leftPart_insert_inl,
              show SimplicialFan.leftPart ({Sum.inl F} : Finset (BergmanRay M₁ ⊕ BergmanRay M₂)) =
                {F} by simpa using SimplicialFan.leftPart_insert_inl (V₂ := BergmanRay M₂) F ∅]
              at hcone
            let sv : (bergmanFan M₁).StarVert F₁ := ⟨F, hEq, hcone.1⟩
            let K := (bergmanStarRankOneIso M₁ F₁ hrk₁).toEquiv sv
            have hK : (φ K).1 = F := congrArg Subtype.val
              ((bergmanStarRankOneIso M₁ F₁ hrk₁).toEquiv.symm_apply_apply sv)
            exact hFnot (Finset.mem_image.mpr ⟨K, Finset.mem_univ K, hK⟩)
          rw [seq.rayCoeff_starOrigRay_eq_zero_of_not_adj (Sum.inl F₁) u hnot_cone, zero_mul]
      rw [himg_sub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [hrc_inl u K, bergmanStarRankOneIso_symm_val]
        simp [hxF]
      · intro K₁ _ K₂ _ hEq
        exact φ.injective (Subtype.ext hEq)
    · refine Finset.sum_congr rfl fun G _ ↦ by rw [hrc_inr u G]
  have hE₁_mem : ∀ x ∈ E₁, x ∈ E ∧ x ∉ F₁.val := fun x hx ↦ by
    rw [hE₁_def] at hx; exact Finset.mem_filter.mp hx
  have hres₁ : ResolvesOn seq₁ E₁ := by
    intro i hi j hj u₁ u₂ hu₁₂
    have hi' := hE₁_mem i hi
    have hj' := hE₁_mem j hj
    dsimp only
    rw [hsubdivZ_eq u₁ hi'.2, hsubdivZ_eq u₁ hj'.2, hsubdivZ_eq u₂ hi'.2, hsubdivZ_eq u₂ hj'.2]
    have hcone : ({u₁.1, u₂.1} : Finset V) ∈ S.cones := by
      have h1 := (SimplicialFan.mem_star_cones_iff S w₁).mp hu₁₂
      refine S.down_closed h1 fun z hz ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inr ((S.mem_starLift_iff w₁ _ _).mpr ⟨u₁, by simp, rfl⟩)
      · exact Or.inr ((S.mem_starLift_iff w₁ _ _).mpr ⟨u₂, by simp, rfl⟩)
    exact hres i hi'.1 j hj'.1 u₁.1 u₂.1 hcone
  refine ⟨hres₁, ?_⟩
  let _ : Nonempty E := ⟨e⟩
  let _ : Nonempty E₁ := ⟨e₁⟩
  let e₁E : E := ⟨e₁.1, (hE₁_mem e₁.1 e₁.2).1⟩
  have he₁_notF : e₁.1 ∉ F₁.val := (hE₁_mem e₁.1 e₁.2).2
  have hmin_w₁ : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₁) = 0 := by
    apply le_antisymm
    · calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₁)
          ≤ subdivZReal seq E w₁ e₁E := Finset.inf'_le _ (Finset.mem_univ e₁E)
        _ = 0 := by rw [subdivZReal_apply, subdivZ_origRay_inl]; simp [e₁E, he₁_notF]
    · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ Nat.cast_nonneg _
  have hmin_eq : ∀ u : S.StarVert w₁,
      Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E u.1) =
        Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₁ E₁ u) := by
    intro u
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      have hi' := hE₁_mem i.1 i.2
      rw [subdivZReal_apply, hsubdivZ_eq u hi'.2]
      exact Finset.inf'_le (subdivZReal seq E u.1) (Finset.mem_univ (⟨i.1, hi'.1⟩ : E))
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      by_cases hiF : i.1 ∈ F₁.val
      · have hcompat := hres.compat w₁ u.1 u.2.2 i e₁E
        have h1 : subdivZReal seq E w₁ i = 1 := by
          rw [subdivZReal_apply, subdivZ_origRay_inl]; simp [hiF]
        have h0 : subdivZReal seq E w₁ e₁E = 0 := by
          rw [subdivZReal_apply, subdivZ_origRay_inl]; simp [e₁E, he₁_notF]
        have hle : subdivZReal seq E u.1 e₁E ≤ subdivZReal seq E u.1 i := by nlinarith
        have hinf : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₁ E₁ u) ≤
            subdivZReal seq E u.1 e₁E := by
          calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₁ E₁ u)
              ≤ subdivZReal seq₁ E₁ u e₁ := Finset.inf'_le _ (Finset.mem_univ e₁)
            _ = subdivZReal seq E u.1 e₁E := by
              rw [subdivZReal_apply, subdivZReal_apply, hsubdivZ_eq u he₁_notF]
        exact hinf.trans hle
      · have hi₁ : i.1 ∈ E₁ := by rw [hE₁_def]; exact Finset.mem_filter.mpr ⟨i.2, hiF⟩
        calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₁ E₁ u)
            ≤ subdivZReal seq₁ E₁ u ⟨i.1, hi₁⟩ := Finset.inf'_le _ (Finset.mem_univ _)
          _ = subdivZReal seq E u.1 i := by
            rw [subdivZReal_apply, subdivZReal_apply, hsubdivZ_eq u hiF]
  have hstar_gamma : S.starPull w₁ (conormalGamma seq E e).1 = (conormalGamma seq₁ E₁ e₁).1 := by
    rw [conormalGamma_eq_of_mem seq hE₁ hE₂ e e₁E, conormalGamma_val, map_sum]
    have hsub : (∑ x : V, S.starPull w₁ ((subdivZReal seq E x e₁E -
          Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E x)) • S.rayClass x)) =
        ∑ x ∈ (Finset.univ : Finset (S.StarVert w₁)).map ⟨Subtype.val, Subtype.val_injective⟩,
          S.starPull w₁ ((subdivZReal seq E x e₁E -
            Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E x)) • S.rayClass x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [map_smul]
      by_cases hxw : x = w₁
      · subst hxw
        rw [hmin_w₁, subdivZReal_apply, subdivZ_origRay_inl]
        simp [e₁E, he₁_notF]
      · have hnot : ({w₁, x} : Finset V) ∉ S.cones := fun hcone ↦
          hx (Finset.mem_map.mpr ⟨⟨x, hxw, hcone⟩, Finset.mem_univ _, rfl⟩)
        rw [S.starPull_rayClass_of_notMem w₁ x hxw hnot, smul_zero]
    rw [hsub, Finset.sum_map, conormalGamma_val]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [map_smul, S.starPull_rayClass_of_mem w₁ u, hmin_eq u, subdivZReal_apply,
      subdivZReal_apply, hsubdivZ_eq u he₁_notF]
  rw [S.balancedDeg_rayClass_mul (isBalanced_conormal seq) w₁
    ⟨(conormalGamma seq E e).1 ^ (S.dim - 1),
      GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e).2 (S.dim - 1)⟩]
  congr 1
  apply Subtype.ext
  change S.starPull w₁ ((conormalGamma seq E e).1 ^ (S.dim - 1)) =
    (conormalGamma seq₁ E₁ e₁).1 ^ (S.star w₁).dim
  rw [map_pow, hstar_gamma]; rfl

/-- Right star transport: at a rank-`1` flat `G₁` of `M₂` containing `e`, pulling back along
`seq.origRay (Sum.inr G₁)` identifies `deg_S(x_{w₂} · γ^{S.dim - 1})` with
`deg_{S.star w₂}(γ'^{(S.star w₂).dim})` on `(bergmanFan M₁) × (bergmanFan (M₂ ／ G₁))`. -/
private lemma balancedDeg_rayClass_mul_conormalGamma_pow_right
    {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (e : E) (G₁ : BergmanRay M₂) (hrk₂ : M₂.rk (G₁.val : Set α) = 1)
    {E₂ : Finset α} (hE₂_def : E₂ = E.filter fun x ↦ x ∉ G₁.val) (e₂ : E₂)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (hres : ResolvesOn seq E) (hdim_pos : 1 ≤ S.dim) :
    let _ : (M₂ ／ (G₁.val : Set α)).Loopless := contract_loopless_of_isFlat M₂ G₁.isFlat
    let w₂ : V := seq.origRay (Sum.inr G₁)
    let eR := ((SimplicialFan.prodStarInrIso (bergmanFan M₁) (bergmanFan M₂) G₁).trans
      ((SimplicialFan.FanIso.refl (bergmanFan M₁)).prod (bergmanStarRankOneIso M₂ G₁ hrk₂))).symm
    let seq₂ := (seq.starOrigRay (Sum.inr G₁)).compIsoLeft eR
    ResolvesOn seq₂ E₂ ∧
    S.balancedDeg (isBalanced_conormal seq)
      ⟨S.rayClass w₂ * (conormalGamma seq E e).1 ^ (S.dim - 1), by
        have h1 := SetLike.GradedMul.mul_mem (S.rayClass_mem_one w₂)
          (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e).2 (S.dim - 1))
        rwa [Nat.add_sub_of_le hdim_pos] at h1⟩ =
      (S.star w₂).balancedDeg (isBalanced_conormal seq₂)
        ⟨(conormalGamma seq₂ E₂ e₂).1 ^ (S.star w₂).dim,
          GradedAlgebra.pow_mem_of_mem_one (S.star w₂).piece
            (conormalGamma seq₂ E₂ e₂).2 (S.star w₂).dim⟩ := by
  dsimp only
  let _ : (M₂ ／ (G₁.val : Set α)).Loopless := contract_loopless_of_isFlat M₂ G₁.isFlat
  let w₂ : V := seq.origRay (Sum.inr G₁)
  let eR := ((SimplicialFan.prodStarInrIso (bergmanFan M₁) (bergmanFan M₂) G₁).trans
    ((SimplicialFan.FanIso.refl (bergmanFan M₁)).prod (bergmanStarRankOneIso M₂ G₁ hrk₂))).symm
  let seq₂ := (seq.starOrigRay (Sum.inr G₁)).compIsoLeft eR
  let ψ := (bergmanStarRankOneIso M₂ G₁ hrk₂).toEquiv.symm
  have hrc_inl : ∀ (u : S.StarVert w₂) (F : BergmanRay M₁),
      seq₂.rayCoeff u (Sum.inl F) = seq.rayCoeff u.1 (Sum.inl F) := fun u F ↦ by
    simp only [seq₂]
    rw [SimplicialFan.SubdivSeq.rayCoeff_compIsoLeft,
      SimplicialFan.SubdivSeq.starOrigRay_rayCoeff]
    rfl
  have hrc_inr : ∀ (u : S.StarVert w₂) (K : BergmanRay (M₂ ／ (G₁.val : Set α))),
      seq₂.rayCoeff u (Sum.inr K) = seq.rayCoeff u.1 (Sum.inr (ψ K).1) := fun u K ↦ by
    simp only [seq₂]
    rw [SimplicialFan.SubdivSeq.rayCoeff_compIsoLeft,
      SimplicialFan.SubdivSeq.starOrigRay_rayCoeff]
    rfl
  have hsubdivZ_eq : ∀ (u : S.StarVert w₂) {x : α}, x ∉ G₁.val →
      subdivZ seq₂ u x = subdivZ seq u.1 x := by
    intro u x hxG
    rw [subdivZ_eq_add, subdivZ_eq_add, subdivX_eq_sum_left, subdivX_eq_sum_left,
      subdivY_eq_sum_right, subdivY_eq_sum_right]
    congr 1
    · refine Finset.sum_congr rfl fun F _ ↦ by rw [hrc_inl u F]
    · have himg_sub : (∑ G : BergmanRay M₂,
          seq.rayCoeff u.1 (Sum.inr G) * (if x ∈ G.val then 1 else 0)) =
          ∑ G ∈ (Finset.univ : Finset (BergmanRay (M₂ ／ (G₁.val : Set α)))).image
            (fun K ↦ (ψ K).1),
            seq.rayCoeff u.1 (Sum.inr G) * (if x ∈ G.val then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun G _ hGnot ↦ ?_
        by_cases hEq : G = G₁
        · subst hEq; simp [hxG]
        · have hnot_cone : ({Sum.inr G₁, Sum.inr G} : Finset (BergmanRay M₁ ⊕ BergmanRay M₂)) ∉
              ((bergmanFan M₁).prod (bergmanFan M₂)).cones := by
            intro hcone
            rw [SimplicialFan.mem_prod_cones_iff, SimplicialFan.rightPart_insert_inr,
              show SimplicialFan.rightPart ({Sum.inr G} : Finset (BergmanRay M₁ ⊕ BergmanRay M₂)) =
                {G} by simpa using SimplicialFan.rightPart_insert_inr (V₁ := BergmanRay M₁) G ∅]
              at hcone
            let sv : (bergmanFan M₂).StarVert G₁ := ⟨G, hEq, hcone.2⟩
            let K := (bergmanStarRankOneIso M₂ G₁ hrk₂).toEquiv sv
            have hK : (ψ K).1 = G := congrArg Subtype.val
              ((bergmanStarRankOneIso M₂ G₁ hrk₂).toEquiv.symm_apply_apply sv)
            exact hGnot (Finset.mem_image.mpr ⟨K, Finset.mem_univ K, hK⟩)
          rw [seq.rayCoeff_starOrigRay_eq_zero_of_not_adj (Sum.inr G₁) u hnot_cone, zero_mul]
      rw [himg_sub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [hrc_inr u K, bergmanStarRankOneIso_symm_val]
        simp [hxG]
      · intro K₁ _ K₂ _ hEq
        exact ψ.injective (Subtype.ext hEq)
  have hE₂_mem : ∀ x ∈ E₂, x ∈ E ∧ x ∉ G₁.val := fun x hx ↦ by
    rw [hE₂_def] at hx; exact Finset.mem_filter.mp hx
  have hres₂ : ResolvesOn seq₂ E₂ := by
    intro i hi j hj u₁ u₂ hu₁₂
    have hi' := hE₂_mem i hi
    have hj' := hE₂_mem j hj
    dsimp only
    rw [hsubdivZ_eq u₁ hi'.2, hsubdivZ_eq u₁ hj'.2, hsubdivZ_eq u₂ hi'.2, hsubdivZ_eq u₂ hj'.2]
    have hcone : ({u₁.1, u₂.1} : Finset V) ∈ S.cones := by
      have h1 := (SimplicialFan.mem_star_cones_iff S w₂).mp hu₁₂
      refine S.down_closed h1 fun z hz ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inr ((S.mem_starLift_iff w₂ _ _).mpr ⟨u₁, by simp, rfl⟩)
      · exact Or.inr ((S.mem_starLift_iff w₂ _ _).mpr ⟨u₂, by simp, rfl⟩)
    exact hres i hi'.1 j hj'.1 u₁.1 u₂.1 hcone
  refine ⟨hres₂, ?_⟩
  let _ : Nonempty E := ⟨e⟩
  let _ : Nonempty E₂ := ⟨e₂⟩
  let e₂E : E := ⟨e₂.1, (hE₂_mem e₂.1 e₂.2).1⟩
  have he₂_notG : e₂.1 ∉ G₁.val := (hE₂_mem e₂.1 e₂.2).2
  have hmin_w₂ : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₂) = 0 := by
    apply le_antisymm
    · calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₂)
          ≤ subdivZReal seq E w₂ e₂E := Finset.inf'_le _ (Finset.mem_univ e₂E)
        _ = 0 := by rw [subdivZReal_apply, subdivZ_origRay_inr]; simp [e₂E, he₂_notG]
    · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ Nat.cast_nonneg _
  have hmin_eq : ∀ u : S.StarVert w₂,
      Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E u.1) =
        Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₂ E₂ u) := by
    intro u
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      have hi' := hE₂_mem i.1 i.2
      rw [subdivZReal_apply, hsubdivZ_eq u hi'.2]
      exact Finset.inf'_le (subdivZReal seq E u.1) (Finset.mem_univ (⟨i.1, hi'.1⟩ : E))
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      by_cases hiG : i.1 ∈ G₁.val
      · have hcompat := hres.compat w₂ u.1 u.2.2 i e₂E
        have h1 : subdivZReal seq E w₂ i = 1 := by
          rw [subdivZReal_apply, subdivZ_origRay_inr]; simp [hiG]
        have h0 : subdivZReal seq E w₂ e₂E = 0 := by
          rw [subdivZReal_apply, subdivZ_origRay_inr]; simp [e₂E, he₂_notG]
        have hle : subdivZReal seq E u.1 e₂E ≤ subdivZReal seq E u.1 i := by nlinarith
        have hinf : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₂ E₂ u) ≤
            subdivZReal seq E u.1 e₂E := by
          calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₂ E₂ u)
              ≤ subdivZReal seq₂ E₂ u e₂ := Finset.inf'_le _ (Finset.mem_univ e₂)
            _ = subdivZReal seq E u.1 e₂E := by
              rw [subdivZReal_apply, subdivZReal_apply, hsubdivZ_eq u he₂_notG]
        exact hinf.trans hle
      · have hi₂ : i.1 ∈ E₂ := by rw [hE₂_def]; exact Finset.mem_filter.mpr ⟨i.2, hiG⟩
        calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq₂ E₂ u)
            ≤ subdivZReal seq₂ E₂ u ⟨i.1, hi₂⟩ := Finset.inf'_le _ (Finset.mem_univ _)
          _ = subdivZReal seq E u.1 i := by
            rw [subdivZReal_apply, subdivZReal_apply, hsubdivZ_eq u hiG]
  have hstar_gamma : S.starPull w₂ (conormalGamma seq E e).1 = (conormalGamma seq₂ E₂ e₂).1 := by
    rw [conormalGamma_eq_of_mem seq hE₁ hE₂ e e₂E, conormalGamma_val, map_sum]
    have hsub : (∑ x : V, S.starPull w₂ ((subdivZReal seq E x e₂E -
          Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E x)) • S.rayClass x)) =
        ∑ x ∈ (Finset.univ : Finset (S.StarVert w₂)).map ⟨Subtype.val, Subtype.val_injective⟩,
          S.starPull w₂ ((subdivZReal seq E x e₂E -
            Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E x)) • S.rayClass x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [map_smul]
      by_cases hxw : x = w₂
      · subst hxw
        rw [hmin_w₂, subdivZReal_apply, subdivZ_origRay_inr]
        simp [e₂E, he₂_notG]
      · have hnot : ({w₂, x} : Finset V) ∉ S.cones := fun hcone ↦
          hx (Finset.mem_map.mpr ⟨⟨x, hxw, hcone⟩, Finset.mem_univ _, rfl⟩)
        rw [S.starPull_rayClass_of_notMem w₂ x hxw hnot, smul_zero]
    rw [hsub, Finset.sum_map, conormalGamma_val]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [map_smul, S.starPull_rayClass_of_mem w₂ u, hmin_eq u, subdivZReal_apply,
      subdivZReal_apply, hsubdivZ_eq u he₂_notG]
  rw [S.balancedDeg_rayClass_mul (isBalanced_conormal seq) w₂
    ⟨(conormalGamma seq E e).1 ^ (S.dim - 1),
      GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e).2 (S.dim - 1)⟩]
  congr 1
  apply Subtype.ext
  change S.starPull w₂ ((conormalGamma seq E e).1 ^ (S.dim - 1)) =
    (conormalGamma seq₂ E₂ e₂).1 ^ (S.star w₂).dim
  rw [map_pow, hstar_gamma]; rfl

end StarTransport

/-! ### 2. Minor Restriction Lemmas and Inductive Evaluation of `deg_S(γ^{S.dim})` -/

section DegreeInduction

variable {α : Type} [Finite α] [DecidableEq α]

omit [DecidableEq α] in
private lemma mem_closure_singleton_iff_rk_pair_eq_one {M : Matroid α} [M.Loopless]
    {e x : α} (he : e ∈ M.E) (hx : x ∈ M.E) :
    x ∈ M.closure {e} ↔ M.rk ({x, e} : Set α) = 1 := by
  have hnl : M.IsNonloop e := (M.isNonloop_iff e).mpr ⟨M.not_isLoop e, he⟩
  have hrk_e : M.rk {e} = 1 := by rw [hnl.indep.rk_eq_ncard, Set.ncard_singleton]
  constructor
  · intro hcl
    have hsub : ({x, e} : Set α) ⊆ M.closure {e} :=
      Set.pair_subset hcl (M.mem_closure_self e he)
    have hle : M.rk ({x, e} : Set α) ≤ 1 := by
      calc M.rk ({x, e} : Set α) ≤ M.rk (M.closure {e}) := M.rk_mono hsub
        _ = M.rk {e} := M.rk_closure_eq {e}
        _ = 1 := hrk_e
    have hge : 1 ≤ M.rk ({x, e} : Set α) := by
      calc 1 = M.rk {e} := hrk_e.symm
        _ ≤ M.rk ({x, e} : Set α) := M.rk_mono (by simp)
    omega
  · intro hrk1
    by_contra hnot
    have hxe : x ≠ e := fun h ↦ hnot (h ▸ M.mem_closure_self e he)
    have hind : M.Indep (insert x {e}) := hnl.indep.insert_indep_iff.mpr (Or.inl ⟨hx, hnot⟩)
    have h2 : M.rk ({x, e} : Set α) = 2 := by
      rw [hind.rk_eq_ncard, Set.ncard_pair hxe]
    omega

omit [DecidableEq α] in
private lemma closure_inter_ground_eq_of_restrict_truncateTo {N M₁ : Matroid α}
    [N.Loopless] [M₁.Loopless] {E : Set α} (hE : E = N.E) (hE₁ : E ⊆ M₁.E)
    {k : ℕ} (hk : 2 ≤ k) (hrest : M₁ ↾ E = N.truncateTo k) {e : α} (he : e ∈ E) :
    M₁.closure {e} ∩ E = N.closure {e} := by
  ext x
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hxcl, hxE⟩
    rw [mem_closure_singleton_iff_rk_pair_eq_one (hE₁ he) (hE₁ hxE)] at hxcl
    have hsub : ({x, e} : Set α) ⊆ E := Set.pair_subset hxE he
    have hrk := congrArg (fun M : Matroid α ↦ M.rk ({x, e} : Set α)) hrest
    rw [restrict_rk_eq M₁ hsub, truncateTo_rk, hxcl] at hrk
    have hle2 : N.rk ({x, e} : Set α) ≤ 2 := by
      calc N.rk ({x, e} : Set α) ≤ ({x, e} : Set α).ncard := N.rk_le_ncard (hX := Set.toFinite _)
        _ ≤ 2 := Set.ncard_insert_le x {e} |>.trans (by simp)
    have hN1 : N.rk ({x, e} : Set α) = 1 := by omega
    exact (mem_closure_singleton_iff_rk_pair_eq_one (hE ▸ he) (hE ▸ hxE)).mpr hN1
  · intro hxcl
    have hxE : x ∈ E := hE ▸ N.closure_subset_ground _ hxcl
    refine ⟨?_, hxE⟩
    have hN1 := (mem_closure_singleton_iff_rk_pair_eq_one (hE ▸ he) (hE ▸ hxE)).mp hxcl
    have hsub : ({x, e} : Set α) ⊆ E := Set.pair_subset hxE he
    have hrk := congrArg (fun M : Matroid α ↦ M.rk ({x, e} : Set α)) hrest
    rw [restrict_rk_eq M₁ hsub, truncateTo_rk, hN1] at hrk
    exact (mem_closure_singleton_iff_rk_pair_eq_one (hE₁ he) (hE₁ hxE)).mpr (by omega)

omit [DecidableEq α] in
private lemma closure_inter_ground_eq_of_restrict_eq {N M₂ : Matroid α}
    [N.Loopless] [M₂.Loopless] {E : Set α} (hE : E = N.E) (hE₂ : E ⊆ M₂.E)
    (hrest : M₂ ↾ E = N) {e : α} (he : e ∈ E) :
    M₂.closure {e} ∩ E = N.closure {e} := by
  ext x
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hxcl, hxE⟩
    rw [mem_closure_singleton_iff_rk_pair_eq_one (hE₂ he) (hE₂ hxE)] at hxcl
    have hsub : ({x, e} : Set α) ⊆ E := Set.pair_subset hxE he
    have hrk := congrArg (fun M : Matroid α ↦ M.rk ({x, e} : Set α)) hrest
    rw [restrict_rk_eq M₂ hsub, hxcl] at hrk
    exact (mem_closure_singleton_iff_rk_pair_eq_one (hE ▸ he) (hE ▸ hxE)).mpr hrk.symm
  · intro hxcl
    have hxE : x ∈ E := hE ▸ N.closure_subset_ground _ hxcl
    refine ⟨?_, hxE⟩
    have hN1 := (mem_closure_singleton_iff_rk_pair_eq_one (hE ▸ he) (hE ▸ hxE)).mp hxcl
    have hsub : ({x, e} : Set α) ⊆ E := Set.pair_subset hxE he
    have hrk := congrArg (fun M : Matroid α ↦ M.rk ({x, e} : Set α)) hrest
    rw [restrict_rk_eq M₂ hsub, hN1] at hrk
    exact (mem_closure_singleton_iff_rk_pair_eq_one (hE₂ he) (hE₂ hxE)).mpr hrk

omit [DecidableEq α] in
private lemma rank_delete_closure_dual {N : Matroid α} [N✶.Loopless] {e : α} (he : e ∈ N.E) :
    (N ＼ N✶.closure {e}).rank + ((N✶.closure {e}).ncard - 1) = N.rank := by
  let G : Set α := N✶.closure {e}
  have hG_sub : G ⊆ N.E := N✶.closure_subset_ground _
  have hnl_d : N✶.IsNonloop e := (N✶.isNonloop_iff e).mpr ⟨N✶.not_isLoop e, he⟩
  have hrk_G : N✶.rk G = 1 := by
    rw [N✶.rk_closure_eq, hnl_d.indep.rk_eq_ncard, Set.ncard_singleton]
  have hcor : N.corank (N.E \ G) = N✶.nullity G := by
    have h := N✶.dual_corank_eq_nullity_compl (X := N.E \ G) (by simp [Set.sdiff_subset])
    simpa [Set.sdiff_sdiff_cancel_left hG_sub] using h
  have hnull : N✶.nullity G = G.ncard - 1 := by
    rw [nullity_def, dual_ground, Set.inter_eq_self_of_subset_left hG_sub, hrk_G]
  have hdel_rk : (N ＼ G).rank = N.rk (N.E \ G) := by
    rw [← rk_ground, delete_ground, delete_rk_eq]
    simp
  have hadd := N.rk_add_corank (N.E \ G)
  rw [← hdel_rk, hcor, hnull] at hadd
  exact hadd

omit [DecidableEq α] in
private lemma contract_closure_restrict_eq_contract_trunc {N M₁ : Matroid α}
    [N.Loopless] [M₁.Loopless] {E : Set α} (hE : E = N.E) (hE₁ : E ⊆ M₁.E)
    {k : ℕ} (hk : 2 ≤ k) (hrest : M₁ ↾ E = N.truncateTo k) {e : α} (he : e ∈ E)
    (hcl_eq : M₁.closure {e} ∩ E = {e}) :
    (M₁ ／ M₁.closure {e}) ↾ (E \ M₁.closure {e}) = (N ／ {e}).truncateTo (k - 1) := by
  have heN : e ∈ N.E := hE ▸ he
  have hnlN : N.IsNonloop e := (N.isNonloop_iff e).mpr ⟨N.not_isLoop e, heN⟩
  have hnl₁ : M₁.IsNonloop e := (M₁.isNonloop_iff e).mpr ⟨M₁.not_isLoop e, hE₁ he⟩
  have hbas₁ : M₁.IsBasis {e} (M₁.closure {e}) := hnl₁.indep.isBasis_closure
  have hE₁_eq : E \ M₁.closure {e} = N.E \ {e} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxE, hxcl⟩
      exact ⟨hE ▸ hxE, fun hxe ↦ hxcl (hxe ▸ M₁.mem_closure_self e (hE₁ he))⟩
    · rintro ⟨hxN, hxe⟩
      have hxE : x ∈ E := hE.symm ▸ hxN
      refine ⟨hxE, fun hxcl ↦ hxe ?_⟩
      have : x ∈ ({e} : Set α) := hcl_eq ▸ ⟨hxcl, hxE⟩
      exact Set.mem_singleton_iff.mp this
  refine Matroid.ext_indep (by rw [restrict_ground_eq, truncateTo_E, contract_ground, hE₁_eq])
    fun I hI ↦ ?_
  rw [restrict_ground_eq] at hI
  have hI_disj_cl : Disjoint I (M₁.closure {e}) :=
    Set.disjoint_left.mpr fun x hxI hxcl ↦ (hI hxI).2 hxcl
  have hI_sub_E : I ⊆ E := hI.trans Set.sdiff_subset
  have hIu_sub_E : I ∪ {e} ⊆ E := Set.union_subset hI_sub_E (Set.singleton_subset_iff.mpr he)
  have hI_disj_e : Disjoint I {e} :=
    Set.disjoint_left.mpr fun x hxI hxe ↦
      (hI hxI).2 (Set.mem_singleton_iff.mp hxe ▸ M₁.mem_closure_self e (hE₁ he))
  have heT : (N.truncateTo k).Indep {e} :=
    (truncateTo_indep_iff N k).mpr ⟨hnlN.indep, by simpa using (by omega : 1 ≤ k)⟩
  rw [restrict_indep_iff, and_iff_left hI, hbas₁.contract_indep_iff,
    and_iff_left hI_disj_cl.symm, ← truncateTo_contractElem N hnlN (by omega),
    heT.contract_indep_iff, and_iff_right hI_disj_e]
  have h1 := congrArg (fun M : Matroid α ↦ M.Indep (I ∪ {e})) hrest
  rw [restrict_indep_iff, and_iff_left hIu_sub_E] at h1
  exact Iff.of_eq h1

omit [DecidableEq α] in
private lemma contract_closure_restrict_eq_contract {N M₂ : Matroid α}
    [N.Loopless] [M₂.Loopless] {E : Set α} (hE : E = N.E) (hE₂ : E ⊆ M₂.E)
    (hrest : M₂ ↾ E = N) {e : α} (he : e ∈ E) :
    (M₂ ／ M₂.closure {e}) ↾ (E \ M₂.closure {e}) = N ／ N.closure {e} := by
  have heN : e ∈ N.E := hE ▸ he
  have hnlN : N.IsNonloop e := (N.isNonloop_iff e).mpr ⟨N.not_isLoop e, heN⟩
  have hnl₂ : M₂.IsNonloop e := (M₂.isNonloop_iff e).mpr ⟨M₂.not_isLoop e, hE₂ he⟩
  have hbas₂ : M₂.IsBasis {e} (M₂.closure {e}) := hnl₂.indep.isBasis_closure
  have hbasN : N.IsBasis {e} (N.closure {e}) := hnlN.indep.isBasis_closure
  have hcl_inter := closure_inter_ground_eq_of_restrict_eq hE hE₂ hrest he
  have hE₂_eq : E \ M₂.closure {e} = N.E \ N.closure {e} := by
    ext x
    simp only [Set.mem_sdiff, ← hcl_inter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxE, hxcl⟩; exact ⟨hE ▸ hxE, fun h ↦ hxcl h.1⟩
    · rintro ⟨hxN, hnot⟩
      have hxE : x ∈ E := hE.symm ▸ hxN
      exact ⟨hxE, fun hxcl ↦ hnot ⟨hxcl, hxE⟩⟩
  refine Matroid.ext_indep (by rw [restrict_ground_eq, contract_ground, hE₂_eq]) fun I hI ↦ ?_
  rw [restrict_ground_eq] at hI
  have hI_disj_cl₂ : Disjoint I (M₂.closure {e}) :=
    Set.disjoint_left.mpr fun x hxI hxcl ↦ (hI hxI).2 hxcl
  have hI_disj_clN : Disjoint I (N.closure {e}) := by
    rw [← hcl_inter]
    exact Set.disjoint_left.mpr fun x hxI hx ↦ (hI hxI).2 hx.1
  have hIu_sub_E : I ∪ {e} ⊆ E :=
    Set.union_subset (hI.trans Set.sdiff_subset) (Set.singleton_subset_iff.mpr he)
  rw [restrict_indep_iff, and_iff_left hI, hbas₂.contract_indep_iff,
    and_iff_left hI_disj_cl₂.symm, hbasN.contract_indep_iff, and_iff_left hI_disj_clN.symm]
  have h1 := congrArg (fun M : Matroid α ↦ M.Indep (I ∪ {e})) hrest
  rw [restrict_indep_iff, and_iff_left hIu_sub_E] at h1
  exact Iff.of_eq h1

omit [Finite α] [DecidableEq α] in
private lemma delete_loopless_local {M : Matroid α} [M.Loopless] (D : Set α) :
    (M ＼ D).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro x _ hx
  exact M.not_isLoop x (delete_isLoop_iff.mp hx).1

/-- **Conormal `γ^{S.dim}` Degree Theorem**: on any resolved subdivision `S` of
`(bergmanFan M₁) × (bergmanFan M₂)` attached to `(N, m)` with `m < N.rank`,
`deg_S(γ^{S.dim}) = [X^{m+1}] T_N(X, 0)`. -/
theorem balancedDeg_conormalGamma_pow_eq_tutteXCoeff :
    ∀ (n : ℕ) {N M₁ M₂ : Matroid α} [N.Nonempty] [N.Loopless] [N✶.Loopless]
      [M₁.Loopless] [M₂.Loopless]
      {E : Finset α} (_ : (E : Set α) = N.E) (_ : N.E.ncard = n)
      {m : ℕ} (_ : m < N.rank)
      (_ : (E : Set α) ⊆ M₁.E) (_ : (E : Set α) ⊆ M₂.E)
      (_ : M₁.rank = N.rank - m)
      (_ : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
      (_ : M₂.rank = N✶.rank)
      (_ : M₂ ↾ (E : Set α) = N✶)
      {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
      (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
      (_ : ResolvesOn seq E) (e₀ : E),
      S.balancedDeg (isBalanced_conormal seq)
        ⟨(conormalGamma seq E e₀).1 ^ S.dim,
          GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ =
        (tutteXCoeff N (m + 1) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N M₁ M₂ _ _ _ _ _ E hE hcard m hm hE₁ hE₂ hM₁_rk hM₁_rest hM₂_rk hM₂_rest
      V _ _ S seq hres e₀
    have hE_ne : (E : Set α).Nonempty := ⟨e₀.1, e₀.2⟩
    have hM₁_ne : M₁.Nonempty := ⟨hE_ne.mono hE₁⟩
    have hM₂_ne : M₂.Nonempty := ⟨hE_ne.mono hE₂⟩
    have hr₁_pos : 1 ≤ M₁.rank := one_le_rank_of_loopless_nonempty M₁
    have hr₂_pos : 1 ≤ M₂.rank := one_le_rank_of_loopless_nonempty M₂
    have hspan₁ : M₁.rk (E : Set α) = M₁.rank := by
      have h := congrArg Matroid.rank hM₁_rest
      rw [restrict_rank_eq M₁, truncateTo_rank] at h
      omega
    have hspan₂ : M₂.rk (E : Set α) = M₂.rank := by
      have h := congrArg Matroid.rank hM₂_rest
      rw [restrict_rank_eq M₂] at h
      omega
    by_cases hr₁_one : M₁.rank = 1
    · rw [balancedDeg_conormalGamma_pow_of_rank_one_left hr₁_one hE₂ hspan₂ e₀ seq]
      have hm_top : m + 1 = N.rank := by omega
      rw [hm_top, tutteXCoeff_rank_eq_one N, Int.cast_one]
    · by_cases hr₂_one : M₂.rank = 1
      · rw [balancedDeg_conormalGamma_pow_of_rank_one_right hr₂_one hE₁ hspan₁ e₀ seq]
        rw [tutteXCoeff_of_dual_rank_one N (by omega) (by omega) (by omega), Int.cast_one]
      · have hr₁ : 2 ≤ M₁.rank := by omega
        have hr₂ : 2 ≤ M₂.rank := by omega
        have hSdim : S.dim = (M₁.rank - 1) + (M₂.rank - 1) := by
          rw [seq.dim_eq, SimplicialFan.prod_dim, bergmanFan_dim, bergmanFan_dim]
        have hdim_pos : 1 ≤ S.dim := by omega
        let _ : Nonempty E := ⟨e₀⟩
        let F₁ : BergmanRay M₁ := closureRay M₁ hr₁ (hE₁ e₀.2)
        let G₁ : BergmanRay M₂ := closureRay M₂ hr₂ (hE₂ e₀.2)
        let w₁ : V := seq.origRay (Sum.inl F₁)
        let w₂ : V := seq.origRay (Sum.inr G₁)
        have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by
          have := seq.origRay_injective h
          cases this
        have hF₁_rk : M₁.rk (F₁.val : Set α) = 1 := by
          rw [coe_closureRay_val, M₁.rk_closure_eq]
          have hnl₁ : M₁.IsNonloop e₀.1 :=
            (M₁.isNonloop_iff e₀.1).mpr ⟨M₁.not_isLoop e₀.1, hE₁ e₀.2⟩
          rw [hnl₁.indep.rk_eq_ncard, Set.ncard_singleton]
        have hG₁_rk : M₂.rk (G₁.val : Set α) = 1 := by
          rw [coe_closureRay_val, M₂.rk_closure_eq]
          have hnl₂ : M₂.IsNonloop e₀.1 :=
            (M₂.isNonloop_iff e₀.1).mpr ⟨M₂.not_isLoop e₀.1, hE₂ e₀.2⟩
          rw [hnl₂.indep.rk_eq_ncard, Set.ncard_singleton]
        -- Expand `γ^{S.dim} = γ · γ^{S.dim - 1}` over all rays `w : V`.
        let c : V → ℝ := fun w ↦ subdivZReal seq E w e₀ -
          Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w)
        have hmul_mem : ∀ w : V,
            S.rayClass w * (conormalGamma seq E e₀).1 ^ (S.dim - 1) ∈ S.piece S.dim := fun w ↦ by
          have h1 := SetLike.GradedMul.mul_mem (S.rayClass_mem_one w)
            (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 (S.dim - 1))
          rwa [Nat.add_sub_of_le hdim_pos] at h1
        have hexpand : S.balancedDeg (isBalanced_conormal seq)
            ⟨(conormalGamma seq E e₀).1 ^ S.dim,
              GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ =
            ∑ w : V, c w * S.balancedDeg (isBalanced_conormal seq)
              ⟨S.rayClass w * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w⟩ := by
          have hpow : (⟨(conormalGamma seq E e₀).1 ^ S.dim,
                GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ :
                S.piece S.dim) =
              ∑ w : V, c w •
                ⟨S.rayClass w * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w⟩ := by
            apply Subtype.ext
            rw [Submodule.coe_sum]
            change (conormalGamma seq E e₀).1 ^ S.dim =
              ∑ w : V, c w • (S.rayClass w * (conormalGamma seq E e₀).1 ^ (S.dim - 1))
            conv_lhs =>
              rw [show S.dim = (S.dim - 1) + 1 by omega, pow_succ']
              arg 1
              rw [conormalGamma_val]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [smul_mul_assoc]
          rw [hpow, map_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        -- All rays `w ∉ {w₁, w₂}` vanish.
        have hsum_two : (∑ w : V, c w * S.balancedDeg (isBalanced_conormal seq)
              ⟨S.rayClass w * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w⟩) =
            c w₁ * S.balancedDeg (isBalanced_conormal seq)
              ⟨S.rayClass w₁ * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w₁⟩ +
            c w₂ * S.balancedDeg (isBalanced_conormal seq)
              ⟨S.rayClass w₂ * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w₂⟩ := by
          have hsub : (∑ w : V, c w * S.balancedDeg (isBalanced_conormal seq)
                ⟨S.rayClass w * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w⟩) =
              ∑ w ∈ ({w₁, w₂} : Finset V), c w * S.balancedDeg (isBalanced_conormal seq)
                ⟨S.rayClass w * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w⟩ := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            have hne1 : w ≠ w₁ := fun h ↦ hw (by simp [h])
            have hne2 : w ≠ w₂ := fun h ↦ hw (by simp [h])
            by_cases hpos : ∃ j : E, subdivZ seq w j.1 < subdivZ seq w e₀.1
            · rw [balancedDeg_rayClass_mul_conormalGamma_pow_eq_zero hE hE₁ hE₂ hM₁_rk hM₁_rest
                hM₂_rk hM₂_rest hr₁ hr₂ seq hres e₀ w hpos (Or.inl ⟨hne1, hne2⟩), mul_zero]
            · push Not at hpos
              have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w) =
                  subdivZReal seq E w e₀ := by
                apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ e₀))
                refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
                rw [subdivZReal_apply, subdivZReal_apply]
                exact_mod_cast hpos j
              have hcw0 : c w = 0 := by dsimp only [c]; rw [hinf_eq, sub_self]
              rw [hcw0, zero_mul]
          rw [hsub, Finset.sum_pair hw₁₂]
        rw [hexpand, hsum_two]
        have heN : e₀.1 ∈ N.E := hE ▸ e₀.2
        have hl : ¬ N.IsLoop e₀.1 := N.not_isLoop e₀.1
        have hc : ¬ N.IsColoop e₀.1 := fun hcol ↦ N✶.not_isLoop e₀.1 hcol.dual_isLoop
        have hnlN : N.IsNonloop e₀.1 := (N.isNonloop_iff e₀.1).mpr ⟨hl, heN⟩
        have hnlNd : N✶.IsNonloop e₀.1 := (N✶.isNonloop_iff e₀.1).mpr ⟨N✶.not_isLoop e₀.1, heN⟩
        -- Left term equals `(tutteXCoeff (N ／ {e₀}) (m + 1) : ℝ)`.
        let E₁ : Finset α := E.filter fun x ↦ x ∉ F₁.val
        have hE₁_ne : E₁.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : (E : Set α) ⊆ (F₁.val : Set α) := fun x hx ↦ by
            by_contra hnot
            exact Finset.notMem_empty x (hemp ▸ Finset.mem_filter.mpr ⟨hx, hnot⟩)
          have hle := M₁.rk_mono hsub
          omega
        obtain ⟨x₁, hx₁⟩ := hE₁_ne
        let e₁ : E₁ := ⟨x₁, hx₁⟩
        have hx₁_mem := Finset.mem_filter.mp hx₁
        have hcw₁ : c w₁ = 1 := by
          have hmin0 : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₁) = 0 := by
            apply le_antisymm
            · calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₁)
                  ≤ subdivZReal seq E w₁ ⟨x₁, hx₁_mem.1⟩ := Finset.inf'_le _ (Finset.mem_univ _)
                _ = 0 := by rw [subdivZReal_apply, subdivZ_origRay_inl]; simp [hx₁_mem.2]
            · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ Nat.cast_nonneg _
          have he₁_val : subdivZReal seq E w₁ e₀ = 1 := by
            rw [subdivZReal_apply, subdivZ_origRay_inl]
            simp [F₁, mem_closureRay_val, M₁.mem_closure_self e₀.1 (hE₁ e₀.2)]
          dsimp only [c]
          rw [hmin0, he₁_val, sub_zero]
        have hpos₁ : ∃ j : E, subdivZ seq w₁ j.1 < subdivZ seq w₁ e₀.1 := by
          refine ⟨⟨x₁, hx₁_mem.1⟩, ?_⟩
          rw [subdivZ_origRay_inl, subdivZ_origRay_inl]
          simp [hx₁_mem.2, F₁, mem_closureRay_val, M₁.mem_closure_self e₀.1 (hE₁ e₀.2)]
        have hcl₁_eq : M₁.closure {e₀.1} ∩ (E : Set α) = N.closure {e₀.1} :=
          closure_inter_ground_eq_of_restrict_truncateTo hE hE₁ (by omega) hM₁_rest e₀.2
        have hLeft : c w₁ * S.balancedDeg (isBalanced_conormal seq)
              ⟨S.rayClass w₁ * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w₁⟩ =
            (tutteXCoeff (N ／ {e₀.1}) (m + 1) : ℝ) := by
          by_cases hcl_sing : M₁.closure {e₀.1} ∩ (E : Set α) = {e₀.1}
          · have hNcl : N.closure {e₀.1} = {e₀.1} := hcl₁_eq.symm.trans hcl_sing
            rw [hcw₁, one_mul]
            let _ : (M₁ ／ (F₁.val : Set α)).Loopless := contract_loopless_of_isFlat M₁ F₁.isFlat
            obtain ⟨hres₁, htr₁⟩ := balancedDeg_rayClass_mul_conormalGamma_pow_left hE₁ hE₂ e₀ F₁
              hF₁_rk (E₁ := E₁) rfl e₁ seq hres hdim_pos
            rw [htr₁]
            have hE₁_coe : (E₁ : Set α) = (N ／ {e₀.1}).E := by
              ext x
              simp only [E₁, Finset.mem_coe, Finset.mem_filter, mem_closureRay_val,
                contract_ground, Set.mem_sdiff, Set.mem_singleton_iff, F₁]
              constructor
              · rintro ⟨hxE, hxcl⟩
                exact ⟨hE ▸ Finset.mem_coe.mpr hxE,
                  fun hxe ↦ hxcl (hxe ▸ M₁.mem_closure_self e₀.1 (hE₁ e₀.2))⟩
              · rintro ⟨hxN, hxe⟩
                have hxE : x ∈ (E : Set α) := hE.symm ▸ hxN
                exact ⟨Finset.mem_coe.mp hxE,
                  fun hxcl ↦ hxe (Set.mem_singleton_iff.mp (hcl_sing ▸ ⟨hxcl, hxE⟩))⟩
            have hncard₁ : (N ／ {e₀.1}).E.ncard < n := by
              rw [← hcard, contract_ground]
              exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr heN) N.ground_finite
            let _ : (N ／ {e₀.1}).Nonempty := ⟨hE₁_coe ▸ ⟨x₁, Finset.mem_coe.mpr hx₁⟩⟩
            let _ : (N ／ {e₀.1}).Loopless :=
              contract_loopless_of_isFlat N (hNcl ▸ N.isFlat_closure {e₀.1})
            let _ : (N ／ {e₀.1})✶.Loopless := by rw [dual_contract]; exact delete_loopless_local _
            have hNcon_rk : (N ／ {e₀.1}).rank + 1 = N.rank := hnlN.contractElem_rank_add_one_eq
            have hM₁con_rk : (M₁ ／ (F₁.val : Set α)).rank = (N ／ {e₀.1}).rank - m := by
              have h1 := contract_rank_add_rk_eq M₁ (F₁.val : Set α)
              omega
            have hE₁_sub₁ : (E₁ : Set α) ⊆ (M₁ ／ (F₁.val : Set α)).E := by
              intro x hx
              have hx' := Finset.mem_filter.mp hx
              exact ⟨hE₁ hx'.1, hx'.2⟩
            have hE₁_sub₂ : (E₁ : Set α) ⊆ M₂.E :=
              (Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hE₂
            have hM₁con_rest : (M₁ ／ (F₁.val : Set α)) ↾ (E₁ : Set α) =
                (N ／ {e₀.1}).truncateTo ((N ／ {e₀.1}).rank - m) := by
              have hEqE₁ : (E₁ : Set α) = (E : Set α) \ M₁.closure {e₀.1} := by
                ext x; simp [E₁, F₁, mem_closureRay_val]
              rw [coe_closureRay_val, hEqE₁,
                contract_closure_restrict_eq_contract_trunc hE hE₁ (by omega) hM₁_rest e₀.2
                  hcl_sing]
              congr 1; omega
            have hM₂con_rk : M₂.rank = (N ／ {e₀.1})✶.rank := by
              rw [dual_contract]
              have hnc_d : ¬ N✶.IsColoop e₀.1 := fun hcol ↦
                hl (by simpa using hcol.dual_isLoop)
              rw [deleteElem_rank_eq_of_not_isColoop hnc_d, hM₂_rk]
            have hM₂con_rest : M₂ ↾ (E₁ : Set α) = (N ／ {e₀.1})✶ := by
              rw [dual_contract, hE₁_coe, contract_ground, ← hE]
              have h1 : M₂ ↾ ((E : Set α) \ {e₀.1}) = (M₂ ↾ (E : Set α)) ＼ {e₀.1} := by
                rw [delete_eq_restrict, restrict_ground_eq, restrict_restrict_eq _ Set.sdiff_subset]
              rw [h1, hM₂_rest]
            exact ih (N ／ {e₀.1}).E.ncard hncard₁ hE₁_coe rfl (by omega) hE₁_sub₁ hE₁_sub₂
              hM₁con_rk hM₁con_rest hM₂con_rk hM₂con_rest _ hres₁ e₁
          · rw [balancedDeg_rayClass_mul_conormalGamma_pow_eq_zero hE hE₁ hE₂ hM₁_rk hM₁_rest
              hM₂_rk hM₂_rest hr₁ hr₂ seq hres e₀ w₁ hpos₁ (Or.inr (Or.inl ⟨rfl, hcl_sing⟩)),
              mul_zero]
            have hNcl_ne : N.closure {e₀.1} ≠ {e₀.1} := hcl₁_eq ▸ hcl_sing
            rw [tutteXCoeff_contractElem_eq_zero_of_closure_ne_singleton heN hNcl_ne, Int.cast_zero]
        -- Right term equals `(tutteXCoeff (N ＼ {e₀}) (m + 1) : ℝ)`.
        let E₂ : Finset α := E.filter fun x ↦ x ∉ G₁.val
        have hE₂_ne : E₂.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : (E : Set α) ⊆ (G₁.val : Set α) := fun x hx ↦ by
            by_contra hnot
            exact Finset.notMem_empty x (hemp ▸ Finset.mem_filter.mpr ⟨hx, hnot⟩)
          have hle := M₂.rk_mono hsub
          omega
        obtain ⟨x₂, hx₂⟩ := hE₂_ne
        let e₂ : E₂ := ⟨x₂, hx₂⟩
        have hx₂_mem := Finset.mem_filter.mp hx₂
        have hcw₂ : c w₂ = 1 := by
          have hmin0 : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₂) = 0 := by
            apply le_antisymm
            · calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w₂)
                  ≤ subdivZReal seq E w₂ ⟨x₂, hx₂_mem.1⟩ := Finset.inf'_le _ (Finset.mem_univ _)
                _ = 0 := by rw [subdivZReal_apply, subdivZ_origRay_inr]; simp [hx₂_mem.2]
            · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ Nat.cast_nonneg _
          have he₂_val : subdivZReal seq E w₂ e₀ = 1 := by
            rw [subdivZReal_apply, subdivZ_origRay_inr]
            simp [G₁, mem_closureRay_val, M₂.mem_closure_self e₀.1 (hE₂ e₀.2)]
          dsimp only [c]
          rw [hmin0, he₂_val, sub_zero]
        have hpos₂ : ∃ j : E, subdivZ seq w₂ j.1 < subdivZ seq w₂ e₀.1 := by
          refine ⟨⟨x₂, hx₂_mem.1⟩, ?_⟩
          rw [subdivZ_origRay_inr, subdivZ_origRay_inr]
          simp [hx₂_mem.2, G₁, mem_closureRay_val, M₂.mem_closure_self e₀.1 (hE₂ e₀.2)]
        have hcl₂_eq : M₂.closure {e₀.1} ∩ (E : Set α) = N✶.closure {e₀.1} :=
          closure_inter_ground_eq_of_restrict_eq (by simpa using hE) hE₂ hM₂_rest e₀.2
        have hE₂_coe : (E₂ : Set α) = (N ＼ N✶.closure {e₀.1}).E := by
          ext x
          simp only [E₂, Finset.mem_coe, Finset.mem_filter, mem_closureRay_val,
            delete_ground, Set.mem_sdiff, G₁, ← hcl₂_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨hxE, hxcl⟩; exact ⟨hE ▸ Finset.mem_coe.mpr hxE, fun h ↦ hxcl h.1⟩
          · rintro ⟨hxN, hnot⟩
            have hxE : x ∈ (E : Set α) := hE.symm ▸ hxN
            exact ⟨Finset.mem_coe.mp hxE, fun hxcl ↦ hnot ⟨hxcl, hxE⟩⟩
        let _ : (N ＼ N✶.closure {e₀.1}).Nonempty := ⟨hE₂_coe ▸ ⟨x₂, Finset.mem_coe.mpr hx₂⟩⟩
        have hRight : c w₂ * S.balancedDeg (isBalanced_conormal seq)
              ⟨S.rayClass w₂ * (conormalGamma seq E e₀).1 ^ (S.dim - 1), hmul_mem w₂⟩ =
            (tutteXCoeff (N ＼ {e₀.1}) (m + 1) : ℝ) := by
          let ks : ℕ := (N✶.closure {e₀.1}).ncard - 1
          by_cases hks : m < ks
          · rw [balancedDeg_rayClass_mul_conormalGamma_pow_eq_zero hE hE₁ hE₂ hM₁_rk hM₁_rest
              hM₂_rk hM₂_rest hr₁ hr₂ seq hres e₀ w₂ hpos₂ (Or.inr (Or.inr ⟨rfl, hks⟩)),
              mul_zero]
            by_cases hlt1 : m + 1 < ks
            · rw [tutteXCoeff_delete_closure_dual_eq_zero heN hlt1, Int.cast_zero]
            · have heq1 : m + 1 = ks := by omega
              rw [tutteXCoeff_delete_closure_dual heN (by omega), heq1, Nat.sub_self,
                tutteXCoeff_zero_of_nonempty (N ＼ N✶.closure {e₀.1}), Int.cast_zero]
          · have hks_le : ks ≤ m := by omega
            rw [hcw₂, one_mul, tutteXCoeff_delete_closure_dual heN (by omega)]
            let _ : (M₂ ／ (G₁.val : Set α)).Loopless := contract_loopless_of_isFlat M₂ G₁.isFlat
            obtain ⟨hres₂, htr₂⟩ := balancedDeg_rayClass_mul_conormalGamma_pow_right hE₁ hE₂ e₀ G₁
              hG₁_rk (E₂ := E₂) rfl e₂ seq hres hdim_pos
            rw [htr₂]
            have hncard₂ : (N ＼ N✶.closure {e₀.1}).E.ncard < n := by
              rw [← hcard, delete_ground]
              refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩ N.ground_finite
              exact (hsub heN).2 (N✶.mem_closure_self e₀.1 heN)
            let _ : (N ＼ N✶.closure {e₀.1}).Loopless := delete_loopless_local _
            let _ : (N ＼ N✶.closure {e₀.1})✶.Loopless := by
              rw [dual_delete]; exact contract_loopless_of_isFlat N✶ (N✶.isFlat_closure {e₀.1})
            have hNdel_rk : (N ＼ N✶.closure {e₀.1}).rank + ks = N.rank :=
              rank_delete_closure_dual heN
            let m₂ : ℕ := m - ks
            have hm₂_add : m₂ + 1 = m + 1 - ks := by omega
            have hm₂_lt : m₂ < (N ＼ N✶.closure {e₀.1}).rank := by omega
            have hM₁del_rk : M₁.rank = (N ＼ N✶.closure {e₀.1}).rank - m₂ := by omega
            have hE₂_sub₁ : (E₂ : Set α) ⊆ M₁.E :=
              (Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hE₁
            have hE₂_sub₂ : (E₂ : Set α) ⊆ (M₂ ／ (G₁.val : Set α)).E := by
              intro x hx
              have hx' := Finset.mem_filter.mp hx
              exact ⟨hE₂ hx'.1, hx'.2⟩
            have hM₁del_rest : M₁ ↾ (E₂ : Set α) =
                (N ＼ N✶.closure {e₀.1}).truncateTo ((N ＼ N✶.closure {e₀.1}).rank - m₂) := by
              have hE₂_subE : (E₂ : Set α) ⊆ (E : Set α) :=
                Finset.coe_subset.mpr (Finset.filter_subset _ _)
              rw [← restrict_restrict_eq M₁ hE₂_subE, hM₁_rest, hE₂_coe, delete_ground,
                ← truncateTo_E N (N.rank - m), ← delete_eq_restrict, truncateTo_delete]
              congr 1; omega
            have hM₂del_rk : (M₂ ／ (G₁.val : Set α)).rank = (N ＼ N✶.closure {e₀.1})✶.rank := by
              rw [dual_delete]
              have h1 := contract_rank_add_rk_eq M₂ (G₁.val : Set α)
              have h2 := contract_rank_add_rk_eq N✶ (N✶.closure {e₀.1})
              have h3 : N✶.rk (N✶.closure {e₀.1}) = 1 := by
                rw [N✶.rk_closure_eq, hnlNd.indep.rk_eq_ncard, Set.ncard_singleton]
              omega
            have hM₂del_rest : (M₂ ／ (G₁.val : Set α)) ↾ (E₂ : Set α) =
                (N ＼ N✶.closure {e₀.1})✶ := by
              rw [dual_delete]
              have hEqE₂ : (E₂ : Set α) = (E : Set α) \ M₂.closure {e₀.1} := by
                ext x; simp [E₂, G₁, mem_closureRay_val]
              rw [coe_closureRay_val, hEqE₂]
              exact contract_closure_restrict_eq_contract (by simpa using hE) hE₂ hM₂_rest e₀.2
            rw [← hm₂_add]
            exact ih (N ＼ N✶.closure {e₀.1}).E.ncard hncard₂ hE₂_coe rfl hm₂_lt hE₂_sub₁ hE₂_sub₂
              hM₁del_rk hM₁del_rest hM₂del_rk hM₂del_rest _ hres₂ e₂
        rw [hLeft, hRight, tutteXCoeff_eq_add_of_not_isLoop_of_not_isColoop heN hl hc, Int.cast_add,
          add_comm]

end DegreeInduction

/-! ### 3. Mixed Intersection Numbers and Conormal Kähler Algebra Packaging -/

section Packaging

variable {α : Type} [Finite α] [DecidableEq α]

/-- **Conormal Mixed Intersection Theorem**: on any resolved subdivision `S` of
`(bergmanFan M) × (bergmanFan M✶)` for a finite nonempty loopless coloopless matroid `M`,
`deg_S(δ^m · γ^{S.dim - m}) = [X^{m+1}] T_M(X, 0)` for every `m ≤ S.dim`. -/
theorem balancedDeg_conormalDelta_pow_mul_gamma_eq_tutteXCoeff (M : Matroid α)
    [M.Nonempty] [M.Loopless] [M✶.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M).prod (bergmanFan M✶)) S)
    (hres : ResolvesOn seq (groundFinset M)) (e₀ : groundFinset M)
    {m : ℕ} (hm_le : m ≤ S.dim) :
    S.balancedDeg (isBalanced_conormal seq)
      ⟨(conormalDelta seq).1 ^ m * (conormalGamma seq (groundFinset M) e₀).1 ^ (S.dim - m),
        pow_mul_pow_mem_piece (Nat.add_sub_of_le hm_le)⟩ =
      (tutteXCoeff M (m + 1) : ℝ) := by
  by_cases hm : m < M.rank
  · let _ : (M.truncateTo (M.rank - m)).Loopless := truncateTo_loopless M (by omega)
    let _ : (M.truncateTo (M.rank - m)).Nonempty := truncateTo_nonempty M (M.rank - m)
    obtain ⟨V', _, _, S', seq', hres', hEq⟩ := exists_trunc_conormal_eq m hm seq hres e₀ hm_le
    rw [hEq]
    have hE : (groundFinset M : Set α) = M.E := coe_groundFinset M
    have hE₁ : (groundFinset M : Set α) ⊆ (M.truncateTo (M.rank - m)).E := by
      rw [hE, truncateTo_E]
    have hE₂ : (groundFinset M : Set α) ⊆ M✶.E := by rw [hE, dual_ground]
    have hM₁_rk : (M.truncateTo (M.rank - m)).rank = M.rank - m := by
      rw [truncateTo_rank]; omega
    have hM₁_rest : (M.truncateTo (M.rank - m)) ↾ (groundFinset M : Set α) =
        M.truncateTo (M.rank - m) := by
      rw [hE, ← truncateTo_E M (M.rank - m), restrict_ground_eq_self]
    have hM₂_rest : M✶ ↾ (groundFinset M : Set α) = M✶ := by
      rw [hE, ← dual_ground, restrict_ground_eq_self]
    exact balancedDeg_conormalGamma_pow_eq_tutteXCoeff M.E.ncard hE rfl hm hE₁ hE₂ hM₁_rk
      hM₁_rest rfl hM₂_rest seq' hres' e₀
  · rw [balancedDeg_conormalDelta_pow_mul_gamma_eq_zero_of_rank_le M.rank rfl seq hres e₀
      (by omega) hm_le, tutteXCoeff_eq_zero_of_rank_lt (by omega), Int.cast_zero]

omit [Finite α] [DecidableEq α] in
private lemma pack_conormal_kahler_of_dim_eq {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} {hbal : S.IsBalanced} (hFK : S.FullKahler hbal)
    {d : ℕ} (hd : S.dim = d)
    {δ γ : S.piece 1}
    (hLor : GradedAlgebra.IsLorentzianNefPair S.piece S.dim (S.balancedDeg hbal) δ.2 γ.2)
    (f : ℕ → ℝ)
    (hdeg : ∀ (k : ℕ) (hk : k ≤ S.dim),
      S.balancedDeg hbal ⟨δ.1 ^ (S.dim - k) * γ.1 ^ k,
        pow_mul_pow_mem_piece (Nat.sub_add_cancel hk)⟩ = f k) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (_ : Nontrivial A)
      (𝒜 : ℕ → Submodule ℝ A) (_ : GradedAlgebra 𝒜)
      (_ : ∀ k, FiniteDimensional ℝ (𝒜 k))
      (deg : 𝒜 d →ₗ[ℝ] ℝ)
      (ℓ : A) (hℓ : ℓ ∈ 𝒜 1)
      (δ' γ' : A) (hδ' : δ' ∈ 𝒜 1) (hγ' : γ' ∈ 𝒜 1),
      𝒜 (d + 1) = ⊥ ∧
      GradedAlgebra.SatisfiesKahlerPackage 𝒜 d deg hℓ ∧
      GradedAlgebra.IsLorentzianNefPair 𝒜 d deg hδ' hγ' ∧
      ∀ (k : ℕ) (hk : k ≤ d),
        GradedAlgebra.mixedIntersection 𝒜 d deg hδ' hγ' k hk = f k := by
  subst hd
  obtain ⟨ℓ, hℓ_amp⟩ := hFK.exists_isAmple
  refine ⟨S.ChowRing, inferInstance, inferInstance,
    SimplicialFan.nontrivial_chowRing_of_isBalanced hbal,
    S.piece, S.gradedAlgebraPiece, inferInstance, S.balancedDeg hbal,
    ℓ.1, ℓ.2, δ.1, γ.1, δ.2, γ.2,
    S.piece_eq_bot_of_gt (Nat.lt_succ_self S.dim),
    hFK.kahler hℓ_amp, hLor, fun k hk ↦ ?_⟩
  exact hdeg k hk

omit [DecidableEq α] in
private lemma exists_conormal_kahler_data_fin (M : Matroid α) [M.Nonempty] [M.Loopless]
    [M✶.Loopless] :
    2 ≤ M.E.ncard ∧
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (_ : Nontrivial A)
      (𝒜 : ℕ → Submodule ℝ A) (_ : GradedAlgebra 𝒜)
      (_ : ∀ k, FiniteDimensional ℝ (𝒜 k))
      (deg : 𝒜 (M.E.ncard - 2) →ₗ[ℝ] ℝ)
      (ℓ : A) (hℓ : ℓ ∈ 𝒜 1)
      (δ γ : A) (hδ : δ ∈ 𝒜 1) (hγ : γ ∈ 𝒜 1),
      𝒜 (M.E.ncard - 2 + 1) = ⊥ ∧
      GradedAlgebra.SatisfiesKahlerPackage 𝒜 (M.E.ncard - 2) deg hℓ ∧
      GradedAlgebra.IsLorentzianNefPair 𝒜 (M.E.ncard - 2) deg hδ hγ ∧
      ∀ (k : ℕ) (hk : k ≤ M.E.ncard - 2),
        GradedAlgebra.mixedIntersection 𝒜 (M.E.ncard - 2) deg hδ hγ k hk =
          ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff
            (M.E.ncard - 1 - k) : ℝ) := by
  classical
  have hr1 : 1 ≤ M.rank := one_le_rank_of_loopless_nonempty M
  have hr2 : 1 ≤ M✶.rank := one_le_rank_of_loopless_nonempty M✶
  have hsum := M.rank_add_dual_rank
  have hcard2 : 2 ≤ M.E.ncard := by omega
  refine ⟨hcard2, ?_⟩
  obtain ⟨V, _, _, S, seq, hres⟩ := exists_resolvesOn M M✶ (groundFinset M)
  obtain ⟨e, he⟩ := M.ground_nonempty
  let e₀ : groundFinset M := ⟨e, mem_groundFinset.mpr he⟩
  have hSdim : S.dim = M.E.ncard - 2 := by
    rw [seq.dim_eq, SimplicialFan.prod_dim, bergmanFan_dim, bergmanFan_dim]
    omega
  have hE₁ : (groundFinset M : Set α) ⊆ M.E := by rw [coe_groundFinset]
  have hE₂ : (groundFinset M : Set α) ⊆ M✶.E := by rw [coe_groundFinset, dual_ground]
  refine pack_conormal_kahler_of_dim_eq (fullKahler_conormal seq) hSdim
    (isLorentzianNefPair_conormal seq hE₁ hE₂ hres e₀)
    (fun k ↦ ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff
      (M.E.ncard - 1 - k) : ℝ))
    fun k hk ↦ ?_
  have hm_le : S.dim - k ≤ S.dim := Nat.sub_le S.dim k
  have hdeg := balancedDeg_conormalDelta_pow_mul_gamma_eq_tutteXCoeff M seq hres e₀ hm_le
  have hsub_sub : S.dim - (S.dim - k) = k := Nat.sub_sub_self hk
  have hidx : S.dim - k + 1 = M.E.ncard - 1 - k := by omega
  rw [← tutteXCoeff_def, ← hidx, ← hdeg]
  congr 1
  apply Subtype.ext
  change (conormalDelta seq).1 ^ (S.dim - k) * (conormalGamma seq (groundFinset M) e₀).1 ^ k =
    (conormalDelta seq).1 ^ (S.dim - k) *
      (conormalGamma seq (groundFinset M) e₀).1 ^ (S.dim - (S.dim - k))
  rw [hsub_sub]

/-- **Ardila–Denham–Huh Conormal Kähler Algebra Existence**: for every finite nonempty loopless
coloopless matroid `M` in any universe `u`, constructs the graded conormal Chow algebra satisfying
the Kähler package with Lorentzian nef pair `(δ, γ)` whose mixed intersection numbers equal
`[X^{|E(M)| - 1 - k}] T_M(X, 0)`. -/
theorem exists_conormal_kahler_data.{u} {β : Type u} (M : Matroid β) [M.Finite] [M.Nonempty]
    [M.Loopless] [M.dual.Loopless] :
    2 ≤ M.E.ncard ∧
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (_ : Nontrivial A)
      (𝒜 : ℕ → Submodule ℝ A) (_ : GradedAlgebra 𝒜)
      (_ : ∀ k, FiniteDimensional ℝ (𝒜 k))
      (deg : 𝒜 (M.E.ncard - 2) →ₗ[ℝ] ℝ)
      (ℓ : A) (hℓ : ℓ ∈ 𝒜 1)
      (δ γ : A) (hδ : δ ∈ 𝒜 1) (hγ : γ ∈ 𝒜 1),
      𝒜 (M.E.ncard - 2 + 1) = ⊥ ∧
      GradedAlgebra.SatisfiesKahlerPackage 𝒜 (M.E.ncard - 2) deg hℓ ∧
      GradedAlgebra.IsLorentzianNefPair 𝒜 (M.E.ncard - 2) deg hδ hγ ∧
      ∀ (k : ℕ) (hk : k ≤ M.E.ncard - 2),
        GradedAlgebra.mixedIntersection 𝒜 (M.E.ncard - 2) deg hδ hγ k hk =
          ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff
            (M.E.ncard - 1 - k) : ℝ) := by
  let _ : _root_.Finite M.E := M.ground_finite
  let n : ℕ := M.E.ncard
  let eqv : Fin n ≃ M.E := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq M.E)).symm
  let f : Fin n → β := fun i ↦ (eqv i).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp eqv.injective
  let M' : Matroid (Fin n) := M.comap f
  have hM'_E : M'.E = Set.univ := by
    ext i; simp [M', f]
  have hM'_ncard : M'.E.ncard = M.E.ncard := by
    rw [hM'_E, Set.ncard_univ, Nat.card_fin]
  let g : M.E ≃ M'.E :=
    { toFun := fun x ↦ ⟨eqv.symm x, hM'_E ▸ Set.mem_univ _⟩
      invFun := fun i ↦ eqv i.1
      left_inv := fun x ↦ eqv.apply_symm_apply x
      right_inv := fun i ↦ Subtype.ext (eqv.symm_apply_apply i.1) }
  have hg_img : ∀ I : Set M.E, f '' (Subtype.val '' (g '' I)) = Subtype.val '' I := by
    intro I
    ext x
    simp only [Set.mem_image, g, Equiv.coe_fn_mk, f]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, haI, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, haI, by simp⟩
    · rintro ⟨a, haI, rfl⟩
      refine ⟨eqv.symm a, ⟨⟨eqv.symm a, hM'_E ▸ Set.mem_univ _⟩, ⟨a, haI, rfl⟩, rfl⟩, ?_⟩
      simp
  let iso : M.Iso M' := Iso.ofForallIndep g fun I ↦ by
    rw [comap_indep_iff, hg_img I, and_iff_left hf_inj.injOn]
  let _ : M'.Nonempty := by
    obtain ⟨e, he⟩ := M.ground_nonempty
    exact ⟨⟨(g ⟨e, he⟩).1, (g ⟨e, he⟩).2⟩⟩
  let _ : M'.Loopless := by
    rw [loopless_iff_forall_not_isLoop]
    intro i _ hl
    have hnl : M.IsNonloop (f i) := (M.isNonloop_iff (f i)).mpr ⟨M.not_isLoop (f i), (eqv i).2⟩
    have hind : M'.Indep {i} := by
      rw [comap_indep_iff, Set.image_singleton]
      exact ⟨hnl.indep, Set.injOn_singleton f i⟩
    exact (indep_singleton.mp hind).not_isLoop hl
  let _ : M'✶.Loopless := by
    rw [loopless_iff_forall_not_isLoop]
    intro i _ hl
    have hnl_d : M✶.IsNonloop (f i) :=
      (M✶.isNonloop_iff (f i)).mpr ⟨M✶.not_isLoop (f i), (eqv i).2⟩
    obtain ⟨Bd, hBd_base, hfi_Bd⟩ := hnl_d.indep.exists_isBase_superset
    have hB_base : M.IsBase (M.E \ Bd) := by simpa using hBd_base.compl_isBase_dual
    let B' : Set (Fin n) := f ⁻¹' (M.E \ Bd)
    have hfB' : f '' B' = M.E \ Bd := by
      ext x
      simp only [Set.mem_image, B', Set.mem_preimage]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · rintro ⟨hxE, hxBd⟩
        refine ⟨eqv.symm ⟨x, hxE⟩, ?_, by simp [f]⟩
        simpa [f] using ⟨hxE, hxBd⟩
    have hrange : Set.range f = M.E := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact (eqv j).2
      · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp [f]⟩
    have hB'_base : M'.IsBase B' := by
      rw [comap_isBase_iff, hfB', Set.image_preimage_eq_inter_range, hrange, Set.inter_self]
      exact ⟨hB_base.isBasis_ground, hf_inj.injOn, fun _ h ↦ h.1⟩
    have hBd'_base : M'✶.IsBase (M'.E \ B') := hB'_base.compl_isBase_dual
    have hi_in : i ∈ M'.E \ B' := ⟨hM'_E ▸ Set.mem_univ i, fun h ↦ h.2 (hfi_Bd rfl)⟩
    have hind : M'✶.Indep {i} := hBd'_base.indep.subset (Set.singleton_subset_iff.mpr hi_in)
    exact (indep_singleton.mp hind).not_isLoop hl
  have hdata := exists_conormal_kahler_data_fin M'
  rw [hM'_ncard, ← iso.tuttePoly_eq] at hdata
  exact hdata

end Packaging

end Matroid
