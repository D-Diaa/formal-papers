module

public import PaperLib.Analysis.InnerProductSpace.HalmosTwoSubspaces
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum

/-!
# Five-Part Orthogonal Decomposition and Halmos Spectral Correspondences

Spectral and structural theory for `(N, M)` on a complete complex Hilbert space $H$,
complementing `HalmosTwoSubspaces` and `TwoProjection.Basic`:
1. **Five-part decomposition and Davis symmetry**: $N \cap M$, $N^\perp \cap M^\perp$,
   $N \cap M^\perp$, $N^\perp \cap M$, and `genericPart N M` reduce $P_N, P_M$; Davis's symmetry $V$
   on $(N \cap M^\perp \oplus N^\perp \cap M)^\perp$ satisfies $V(P' - Q')V = -(P' - Q')$.
2. **Canonical Halmos space, cosine, and sine**: on `halmosSpace N M`, `halmosCos N M` and
   `halmosSin N M` are commuting positive contractions with $C^2 + S^2 = I$ giving unitary
   conjugations of $P + Q$, $P - Q$, and $P Q P$.
3. **Halmos spectral correspondences**: $\sigma(P + Q)$, $\sigma(P - Q)$, $\sigma(P Q P) \setminus
   \{0\}$, $\sigma_{\mathbb{R}}(S^2) = 1 - \sigma_{\mathbb{R}}(C^2)$, and spectral equivalences.

## Main declarations
In `PaperLib.ClosedSubmodule` (and `PaperLib.ContinuousLinearMap` for model operators):
`restrictSubspace`, `genericPart`, `fivePartFamily`, `pairwise_isOrtho_fivePartFamily`,
`iSup_fivePartFamily`, `isReducing_proj_fivePartFamily`,
`fivePartFamily_invariant_proj_left`, `fivePartFamily_invariant_proj_right`,
`fivePartFamily_invariant_proj_mul_proj_mul_proj`, `fivePartFamily_invariant_proj_sub_proj`,
`fivePartFamily_invariant_proj_add_proj`, `isInGenericPosition_genericPart`,
`restrict_fivePart_inf`, `restrict_fivePart_orthogonal_inf`,
`restrict_fivePart_inf_orthogonal`, `restrict_fivePart_orthogonal_left_inf`,
`restrict_fivePart_genericPart`, `orthogonal_offDiagonal_invariant_proj_left`,
`orthogonal_offDiagonal_invariant_proj_right`,
`exists_symmetry_intertwining_proj_on_orthogonal_offDiagonal`,
`PaperLib.ContinuousLinearMap.halmosModelCos`, `PaperLib.ContinuousLinearMap.halmosModelSin`,
`halmosSpace`, `halmosCos`, `halmosSin`, `exists_unitary_halmosBlock_of_isInGenericPosition`,
`spectrum_proj_add_proj_eq`, `spectrum_proj_sub_proj_eq`,
`spectrum_proj_mul_proj_mul_proj_sdiff_zero`,
`zero_mem_spectrum_proj_mul_proj_mul_proj_of_nontrivial`,
`spectrum_halmosSinSq_eq_one_sub_spectrum_halmosCosSq`,
`mem_spectrum_proj_mul_proj_mul_proj_iff_mem_spectrum_proj_sub_proj`,
`mem_spectrum_proj_mul_proj_mul_proj_iff_mem_spectrum_proj_add_proj`
(plus `_def`/`_apply`/bound API).
-/

noncomputable section

open InnerProductSpace
open _root_.ClosedSubmodule
open scoped InnerProduct InnerProductSpace

/-! ### Part 1: Five-Part Orthogonal Decomposition -/

namespace PaperLib.ClosedSubmodule

section FivePartDefs
public section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Restrict a closed subspace `A` of `H` to a closed subspace `K` (`A ∩ K` inside `K`). -/
@[expose] def restrictSubspace (K A : ClosedSubmodule ℂ H) : ClosedSubmodule ℂ K where
  toSubmodule := A.toSubmodule.comap K.toSubmodule.subtype
  isClosed' := A.isClosed.preimage continuous_subtype_val
theorem restrictSubspace_def (K A : ClosedSubmodule ℂ H) :
    restrictSubspace K A =
      ⟨A.toSubmodule.comap K.toSubmodule.subtype, A.isClosed.preimage continuous_subtype_val⟩ := rfl

@[simp, grind =] theorem mem_restrictSubspace_iff (K A : ClosedSubmodule ℂ H) (x : K) :
    x ∈ restrictSubspace K A ↔ (x : H) ∈ A := Iff.rfl

/-- The generic part `(N ⊓ M ⊔ Nᗮ ⊓ Mᗮ ⊔ N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ` of two closed subspaces `N, M`. -/
@[expose] def genericPart (N M : ClosedSubmodule ℂ H) : ClosedSubmodule ℂ H :=
  (N ⊓ M ⊔ Nᗮ ⊓ Mᗮ ⊔ N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ
theorem genericPart_def (N M : ClosedSubmodule ℂ H) :
    genericPart N M = (N ⊓ M ⊔ Nᗮ ⊓ Mᗮ ⊔ N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ := rfl

@[grind =] theorem mem_genericPart_iff (N M : ClosedSubmodule ℂ H) (x : H) :
    x ∈ genericPart N M ↔
      x ∈ (N ⊓ M)ᗮ ∧ x ∈ (Nᗮ ⊓ Mᗮ)ᗮ ∧ x ∈ (N ⊓ Mᗮ)ᗮ ∧ x ∈ (Nᗮ ⊓ M)ᗮ := by
  rw [genericPart_def, ← ClosedSubmodule.inf_orthogonal, ← ClosedSubmodule.inf_orthogonal,
    ← ClosedSubmodule.inf_orthogonal]
  simp only [ClosedSubmodule.mem_inf, and_assoc]

/-- The five-part orthogonal decomposition family `(M₀₀, M₁₁, M₀₁, M₁₀, genericPart N M)`. -/
@[expose] def fivePartFamily (N M : ClosedSubmodule ℂ H) : Fin 5 → ClosedSubmodule ℂ H
  | 0 => N ⊓ M | 1 => Nᗮ ⊓ Mᗮ | 2 => N ⊓ Mᗮ | 3 => Nᗮ ⊓ M | 4 => genericPart N M
theorem fivePartFamily_def (N M : ClosedSubmodule ℂ H) :
    fivePartFamily N M = ![N ⊓ M, Nᗮ ⊓ Mᗮ, N ⊓ Mᗮ, Nᗮ ⊓ M, genericPart N M] := by
  ext i x; fin_cases i <;> rfl
@[simp] theorem fivePartFamily_zero (N M : ClosedSubmodule ℂ H) :
    fivePartFamily N M 0 = N ⊓ M := rfl
@[simp] theorem fivePartFamily_one (N M : ClosedSubmodule ℂ H) :
    fivePartFamily N M 1 = Nᗮ ⊓ Mᗮ := rfl
@[simp] theorem fivePartFamily_two (N M : ClosedSubmodule ℂ H) :
    fivePartFamily N M 2 = N ⊓ Mᗮ := rfl
@[simp] theorem fivePartFamily_three (N M : ClosedSubmodule ℂ H) :
    fivePartFamily N M 3 = Nᗮ ⊓ M := rfl
@[simp] theorem fivePartFamily_four (N M : ClosedSubmodule ℂ H) :
    fivePartFamily N M 4 = genericPart N M := rfl

/-- The five parts of `fivePartFamily N M` are pairwise orthogonal. -/
theorem pairwise_isOrtho_fivePartFamily (N M : ClosedSubmodule ℂ H) :
    Pairwise fun i j ↦
      (fivePartFamily N M i).toSubmodule.IsOrtho (fivePartFamily N M j).toSubmodule := by
  have hN := N.toSubmodule.isOrtho_orthogonal_right
  have hM := M.toSubmodule.isOrtho_orthogonal_right
  have toG {A : ClosedSubmodule ℂ H} (h : A ≤ N ⊓ M ⊔ Nᗮ ⊓ Mᗮ ⊔ N ⊓ Mᗮ ⊔ Nᗮ ⊓ M) :
      A.toSubmodule.IsOrtho (genericPart N M).toSubmodule :=
    Submodule.isOrtho_iff_le.mpr (le_trans h (Submodule.le_orthogonal_orthogonal _))
  have h0 := toG (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have h1 := toG (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have h2 := toG (le_sup_right.trans le_sup_left); have h3 := toG le_sup_right
  intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals first
    | exact hN.mono inf_le_left inf_le_left | exact hN.symm.mono inf_le_left inf_le_left
    | exact hM.mono inf_le_right inf_le_right | exact hM.symm.mono inf_le_right inf_le_right
    | exact h0 | exact h0.symm | exact h1 | exact h1.symm
    | exact h2 | exact h2.symm | exact h3 | exact h3.symm

end
end FivePartDefs

section FivePartProps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma mem_restrictSubspace_orthogonal_iff (K A : ClosedSubmodule ℂ H)
    (hAK : ∀ x ∈ K, A.proj x ∈ K) (x : K) : x ∈ (restrictSubspace K A)ᗮ ↔ (x : H) ∈ Aᗮ := by
  rw [ClosedSubmodule.mem_orthogonal, ClosedSubmodule.mem_orthogonal]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ h (y : H) ((mem_restrictSubspace_iff K A y).mp hy)⟩
  have h1 : ⟪A.proj (x : H), y⟫_ℂ = ⟪(x : H), y⟫_ℂ := by
    rw [A.inner_proj_left_eq_right, (A.proj_apply_eq_self_iff).mpr hy]
  have hid : ⟪A.proj (x : H), A.proj (x : H)⟫_ℂ = 0 := by
    rw [← A.inner_proj_left_eq_right, A.proj_apply_idem]
    exact h ⟨A.proj (x : H), hAK x.1 x.2⟩ (A.proj_apply_mem (x : H))
  have hAx0 : A.proj (x : H) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    simpa only [inner_self_eq_norm_sq, map_zero] using congrArg RCLike.re hid
  rw [inner_eq_zero_symm, ← h1, hAx0, inner_zero_left]

public section

/-- When `K` is invariant under `A.proj`, `(restrictSubspace K A).proj = A.proj.restrict hAK`. -/
theorem restrictSubspace_proj_eq (K A : ClosedSubmodule ℂ H) (hAK : ∀ x ∈ K, A.proj x ∈ K) :
    (restrictSubspace K A).proj = A.proj.restrict hAK := by
  ext x : 1; refine Subtype.ext ?_; rw [ClosedSubmodule.proj_def]
  exact congrArg Subtype.val (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (A.proj_apply_mem (x : H) : (⟨A.proj (x : H), hAK x.1 x.2⟩ : K) ∈ _)
    fun w hw ↦ A.toSubmodule.starProjection_inner_eq_zero (x : H) (w : H) hw)

/-- The closed supremum of the five parts of `fivePartFamily N M` is `⊤`. -/
theorem iSup_fivePartFamily (N M : ClosedSubmodule ℂ H) : (⨆ i, fivePartFamily N M i) = ⊤ :=
  eq_top_iff.mpr <| (N ⊓ M ⊔ Nᗮ ⊓ Mᗮ ⊔ N ⊓ Mᗮ ⊔ Nᗮ ⊓ M).sup_orthogonal_eq_top ▸
    sup_le (sup_le (sup_le (sup_le (le_iSup (fivePartFamily N M) 0)
      (le_iSup (fivePartFamily N M) 1)) (le_iSup (fivePartFamily N M) 2))
      (le_iSup (fivePartFamily N M) 3)) (le_iSup (fivePartFamily N M) 4)

end

private lemma mem_genericPart_invariant_of_selfAdjoint {N M : ClosedSubmodule ℂ H} {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (h0 : ∀ y ∈ N ⊓ M, T y ∈ N ⊓ M) (h1 : ∀ y ∈ Nᗮ ⊓ Mᗮ, T y ∈ Nᗮ ⊓ Mᗮ)
    (h2 : ∀ y ∈ N ⊓ Mᗮ, T y ∈ N ⊓ Mᗮ) (h3 : ∀ y ∈ Nᗮ ⊓ M, T y ∈ Nᗮ ⊓ M) :
    ∀ x ∈ genericPart N M, T x ∈ genericPart N M := by
  have inv (K : ClosedSubmodule ℂ H) (hK : ∀ y ∈ K, T y ∈ K) {x : H} (hx : x ∈ Kᗮ) : T x ∈ Kᗮ :=
    (K.mem_orthogonal _).mpr fun y hy ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
      exact (K.mem_orthogonal _).mp hx _ (hK y hy)
  intro x hx; rw [mem_genericPart_iff] at hx ⊢
  exact ⟨inv _ h0 hx.1, inv _ h1 hx.2.1, inv _ h2 hx.2.2.1, inv _ h3 hx.2.2.2⟩

public section

theorem genericPart_invariant_proj_left (N M : ClosedSubmodule ℂ H) :
    ∀ x ∈ genericPart N M, N.proj x ∈ genericPart N M :=
  mem_genericPart_invariant_of_selfAdjoint N.proj_selfAdjoint
    (fun y hy ↦ ⟨N.proj_apply_mem y, by rw [(N.proj_apply_eq_self_iff).mpr hy.1]; exact hy.2⟩)
    (fun y hy ↦ by rw [(N.proj_apply_eq_zero_iff).mpr hy.1]; exact zero_mem _)
    (fun y hy ↦ ⟨N.proj_apply_mem y, by rw [(N.proj_apply_eq_self_iff).mpr hy.1]; exact hy.2⟩)
    (fun y hy ↦ by rw [(N.proj_apply_eq_zero_iff).mpr hy.1]; exact zero_mem _)
theorem genericPart_invariant_proj_right (N M : ClosedSubmodule ℂ H) :
    ∀ x ∈ genericPart N M, M.proj x ∈ genericPart N M :=
  mem_genericPart_invariant_of_selfAdjoint M.proj_selfAdjoint
    (fun y hy ↦ ⟨by rw [(M.proj_apply_eq_self_iff).mpr hy.2]; exact hy.1, M.proj_apply_mem y⟩)
    (fun y hy ↦ by rw [(M.proj_apply_eq_zero_iff).mpr hy.2]; exact zero_mem _)
    (fun y hy ↦ by rw [(M.proj_apply_eq_zero_iff).mpr hy.2]; exact zero_mem _)
    (fun y hy ↦ ⟨by rw [(M.proj_apply_eq_self_iff).mpr hy.2]; exact hy.1, M.proj_apply_mem y⟩)

/-- Each of the five parts of `fivePartFamily N M` reduces both `N.proj` and `M.proj`. -/
theorem isReducing_proj_fivePartFamily (N M : ClosedSubmodule ℂ H) (i : Fin 5) :
    (fivePartFamily N M i).toSubmodule.IsReducing (N.proj : Module.End ℂ H) ∧
      (fivePartFamily N M i).toSubmodule.IsReducing (M.proj : Module.End ℂ H) := by
  have of_inv (K : ClosedSubmodule ℂ H) (hN : ∀ x ∈ K, N.proj x ∈ K)
      (hM : ∀ x ∈ K, M.proj x ∈ K) :
      K.toSubmodule.IsReducing (N.proj : Module.End ℂ H) ∧
        K.toSubmodule.IsReducing (M.proj : Module.End ℂ H) :=
    ⟨(N.proj_selfAdjoint.isSymmetric.isReducing_iff_mem_invtSubmodule _).mpr hN,
      (M.proj_selfAdjoint.isSymmetric.isReducing_iff_mem_invtSubmodule _).mpr hM⟩
  fin_cases i
  · exact of_inv _ (fun _ h ↦ by rwa [(N.proj_apply_eq_self_iff).mpr h.1])
      (fun _ h ↦ by rwa [(M.proj_apply_eq_self_iff).mpr h.2])
  · exact of_inv _ (fun _ h ↦ by rw [(N.proj_apply_eq_zero_iff).mpr h.1]; exact zero_mem _)
      (fun _ h ↦ by rw [(M.proj_apply_eq_zero_iff).mpr h.2]; exact zero_mem _)
  · exact of_inv _ (fun _ h ↦ by rwa [(N.proj_apply_eq_self_iff).mpr h.1])
      (fun _ h ↦ by rw [(M.proj_apply_eq_zero_iff).mpr h.2]; exact zero_mem _)
  · exact of_inv _ (fun _ h ↦ by rw [(N.proj_apply_eq_zero_iff).mpr h.1]; exact zero_mem _)
      (fun _ h ↦ by rwa [(M.proj_apply_eq_self_iff).mpr h.2])
  · exact of_inv _ (genericPart_invariant_proj_left N M) (genericPart_invariant_proj_right N M)

/-- Each part of `fivePartFamily N M` is invariant under `N.proj`. -/
theorem fivePartFamily_invariant_proj_left (N M : ClosedSubmodule ℂ H) (i : Fin 5) :
    ∀ x ∈ fivePartFamily N M i, N.proj x ∈ fivePartFamily N M i :=
  (N.proj_selfAdjoint.isSymmetric.isReducing_iff_mem_invtSubmodule _).mp
    (isReducing_proj_fivePartFamily N M i).1

/-- Each part of `fivePartFamily N M` is invariant under `M.proj`. -/
theorem fivePartFamily_invariant_proj_right (N M : ClosedSubmodule ℂ H) (i : Fin 5) :
    ∀ x ∈ fivePartFamily N M i, M.proj x ∈ fivePartFamily N M i :=
  (M.proj_selfAdjoint.isSymmetric.isReducing_iff_mem_invtSubmodule _).mp
    (isReducing_proj_fivePartFamily N M i).2

/-- Each part of `fivePartFamily N M` is invariant under `N.proj * M.proj * N.proj`. -/
theorem fivePartFamily_invariant_proj_mul_proj_mul_proj (N M : ClosedSubmodule ℂ H) (i : Fin 5) :
    ∀ x ∈ fivePartFamily N M i, (N.proj * M.proj * N.proj) x ∈ fivePartFamily N M i :=
  fun x hx ↦
    fivePartFamily_invariant_proj_left N M i _
      (fivePartFamily_invariant_proj_right N M i _
        (fivePartFamily_invariant_proj_left N M i x hx))

/-- Each part of `fivePartFamily N M` is invariant under `N.proj - M.proj`. -/
theorem fivePartFamily_invariant_proj_sub_proj (N M : ClosedSubmodule ℂ H) (i : Fin 5) :
    ∀ x ∈ fivePartFamily N M i, (N.proj - M.proj) x ∈ fivePartFamily N M i :=
  fun x hx ↦ (fivePartFamily N M i).sub_mem
    (fivePartFamily_invariant_proj_left N M i x hx)
    (fivePartFamily_invariant_proj_right N M i x hx)

/-- Each part of `fivePartFamily N M` is invariant under `N.proj + M.proj`. -/
theorem fivePartFamily_invariant_proj_add_proj (N M : ClosedSubmodule ℂ H) (i : Fin 5) :
    ∀ x ∈ fivePartFamily N M i, (N.proj + M.proj) x ∈ fivePartFamily N M i :=
  fun x hx ↦ (fivePartFamily N M i).add_mem
    (fivePartFamily_invariant_proj_left N M i x hx)
    (fivePartFamily_invariant_proj_right N M i x hx)

/-- Restricting `(N, M)` to `genericPart N M` yields a pair in generic position. -/
theorem isInGenericPosition_genericPart (N M : ClosedSubmodule ℂ H) :
    IsInGenericPosition (restrictSubspace (genericPart N M) N)
      (restrictSubspace (genericPart N M) M) := by
  have hGN := genericPart_invariant_proj_left N M; have hGM := genericPart_invariant_proj_right N M
  have hbot (K : ClosedSubmodule ℂ (genericPart N M)) (h : ∀ x ∈ K, (x : H) = 0) : K = ⊥ :=
    le_bot_iff.mp fun x hx ↦ ClosedSubmodule.mem_bot.mpr (Subtype.ext (h x hx))
  refine ⟨hbot _ fun x hx ↦ ?_, hbot _ fun x hx ↦ ?_, hbot _ fun x hx ↦ ?_, hbot _ fun x hx ↦ ?_⟩
  · have hm : (x : H) ∈ (N ⊓ M) ⊓ (N ⊓ M)ᗮ :=
      ⟨⟨hx.1, hx.2⟩, ((mem_genericPart_iff N M x).mp x.2).1⟩
    rwa [ClosedSubmodule.inf_orthogonal_eq_bot, ClosedSubmodule.mem_bot] at hm
  · have hm : (x : H) ∈ (Nᗮ ⊓ M) ⊓ (Nᗮ ⊓ M)ᗮ :=
      ⟨⟨(mem_restrictSubspace_orthogonal_iff _ N hGN x).mp hx.1, hx.2⟩,
        ((mem_genericPart_iff N M x).mp x.2).2.2.2⟩
    rwa [ClosedSubmodule.inf_orthogonal_eq_bot, ClosedSubmodule.mem_bot] at hm
  · have hm : (x : H) ∈ (N ⊓ Mᗮ) ⊓ (N ⊓ Mᗮ)ᗮ :=
      ⟨⟨hx.2, (mem_restrictSubspace_orthogonal_iff _ M hGM x).mp hx.1⟩,
        ((mem_genericPart_iff N M x).mp x.2).2.2.1⟩
    rwa [ClosedSubmodule.inf_orthogonal_eq_bot, ClosedSubmodule.mem_bot] at hm
  · have hm : (x : H) ∈ (Nᗮ ⊓ Mᗮ) ⊓ (Nᗮ ⊓ Mᗮ)ᗮ :=
      ⟨⟨(mem_restrictSubspace_orthogonal_iff _ N hGN x).mp hx.2,
        (mem_restrictSubspace_orthogonal_iff _ M hGM x).mp hx.1⟩,
        ((mem_genericPart_iff N M x).mp x.2).2.1⟩
    rwa [ClosedSubmodule.inf_orthogonal_eq_bot, ClosedSubmodule.mem_bot] at hm

/-- Reductions of `N.proj * M.proj * N.proj`, `N.proj - M.proj`, and `N.proj + M.proj`
on `N ⊓ M`. -/
theorem restrict_fivePart_inf (N M : ClosedSubmodule ℂ H) :
    (N.proj * M.proj * N.proj).restrict (p := (N ⊓ M).toSubmodule) (q := (N ⊓ M).toSubmodule)
      (fivePartFamily_invariant_proj_mul_proj_mul_proj N M 0) = 1 ∧
    (N.proj - M.proj).restrict (p := (N ⊓ M).toSubmodule) (q := (N ⊓ M).toSubmodule)
      (fivePartFamily_invariant_proj_sub_proj N M 0) = 0 ∧
    (N.proj + M.proj).restrict (p := (N ⊓ M).toSubmodule) (q := (N ⊓ M).toSubmodule)
      (fivePartFamily_invariant_proj_add_proj N M 0) = (2 : ℂ) • 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    ext x : 1; apply Subtype.ext; obtain ⟨h1, h2⟩ := ClosedSubmodule.mem_inf.mp x.2
    erw [ContinuousLinearMap.restrict_apply])
  · simp [ContinuousLinearMap.mul_def, (N.proj_apply_eq_self_iff).mpr h1,
      (M.proj_apply_eq_self_iff).mpr h2]
  · simp [(N.proj_apply_eq_self_iff).mpr h1, (M.proj_apply_eq_self_iff).mpr h2]
  · simp [(N.proj_apply_eq_self_iff).mpr h1, (M.proj_apply_eq_self_iff).mpr h2, two_smul]

/-- Reductions of `N.proj * M.proj * N.proj`, `N.proj - M.proj`, and `N.proj + M.proj`
on `Nᗮ ⊓ Mᗮ`. -/
theorem restrict_fivePart_orthogonal_inf (N M : ClosedSubmodule ℂ H) :
    (N.proj * M.proj * N.proj).restrict
      (p := (Nᗮ ⊓ Mᗮ).toSubmodule) (q := (Nᗮ ⊓ Mᗮ).toSubmodule)
      (fivePartFamily_invariant_proj_mul_proj_mul_proj N M 1) = 0 ∧
    (N.proj - M.proj).restrict (p := (Nᗮ ⊓ Mᗮ).toSubmodule) (q := (Nᗮ ⊓ Mᗮ).toSubmodule)
      (fivePartFamily_invariant_proj_sub_proj N M 1) = 0 ∧
    (N.proj + M.proj).restrict (p := (Nᗮ ⊓ Mᗮ).toSubmodule) (q := (Nᗮ ⊓ Mᗮ).toSubmodule)
      (fivePartFamily_invariant_proj_add_proj N M 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    ext x : 1; apply Subtype.ext; obtain ⟨h1, h2⟩ := ClosedSubmodule.mem_inf.mp x.2
    erw [ContinuousLinearMap.restrict_apply])
  · simp [ContinuousLinearMap.mul_def, (N.proj_apply_eq_zero_iff).mpr h1]; rfl
  · simp [(N.proj_apply_eq_zero_iff).mpr h1, (M.proj_apply_eq_zero_iff).mpr h2]; rfl
  · simp [(N.proj_apply_eq_zero_iff).mpr h1, (M.proj_apply_eq_zero_iff).mpr h2]; rfl

/-- Reductions of `N.proj * M.proj * N.proj`, `N.proj - M.proj`, and `N.proj + M.proj`
on `N ⊓ Mᗮ`. -/
theorem restrict_fivePart_inf_orthogonal (N M : ClosedSubmodule ℂ H) :
    (N.proj * M.proj * N.proj).restrict (p := (N ⊓ Mᗮ).toSubmodule) (q := (N ⊓ Mᗮ).toSubmodule)
      (fivePartFamily_invariant_proj_mul_proj_mul_proj N M 2) = 0 ∧
    (N.proj - M.proj).restrict (p := (N ⊓ Mᗮ).toSubmodule) (q := (N ⊓ Mᗮ).toSubmodule)
      (fivePartFamily_invariant_proj_sub_proj N M 2) = 1 ∧
    (N.proj + M.proj).restrict (p := (N ⊓ Mᗮ).toSubmodule) (q := (N ⊓ Mᗮ).toSubmodule)
      (fivePartFamily_invariant_proj_add_proj N M 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    ext x : 1; apply Subtype.ext; obtain ⟨h1, h2⟩ := ClosedSubmodule.mem_inf.mp x.2
    erw [ContinuousLinearMap.restrict_apply])
  · simp [ContinuousLinearMap.mul_def, (N.proj_apply_eq_self_iff).mpr h1,
      (M.proj_apply_eq_zero_iff).mpr h2]; rfl
  · simp [(N.proj_apply_eq_self_iff).mpr h1, (M.proj_apply_eq_zero_iff).mpr h2]; rfl
  · simp [(N.proj_apply_eq_self_iff).mpr h1, (M.proj_apply_eq_zero_iff).mpr h2]; rfl

/-- Reductions of `N.proj * M.proj * N.proj`, `N.proj - M.proj`, and `N.proj + M.proj`
on `Nᗮ ⊓ M`. -/
theorem restrict_fivePart_orthogonal_left_inf (N M : ClosedSubmodule ℂ H) :
    (N.proj * M.proj * N.proj).restrict (p := (Nᗮ ⊓ M).toSubmodule) (q := (Nᗮ ⊓ M).toSubmodule)
      (fivePartFamily_invariant_proj_mul_proj_mul_proj N M 3) = 0 ∧
    (N.proj - M.proj).restrict (p := (Nᗮ ⊓ M).toSubmodule) (q := (Nᗮ ⊓ M).toSubmodule)
      (fivePartFamily_invariant_proj_sub_proj N M 3) = -1 ∧
    (N.proj + M.proj).restrict (p := (Nᗮ ⊓ M).toSubmodule) (q := (Nᗮ ⊓ M).toSubmodule)
      (fivePartFamily_invariant_proj_add_proj N M 3) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    ext x : 1; apply Subtype.ext; obtain ⟨h1, h2⟩ := ClosedSubmodule.mem_inf.mp x.2
    erw [ContinuousLinearMap.restrict_apply])
  · simp [ContinuousLinearMap.mul_def, (N.proj_apply_eq_zero_iff).mpr h1]; rfl
  · simp [(N.proj_apply_eq_zero_iff).mpr h1, (M.proj_apply_eq_self_iff).mpr h2]; rfl
  · simp [(N.proj_apply_eq_zero_iff).mpr h1, (M.proj_apply_eq_self_iff).mpr h2]; rfl

/-- Reductions of `N.proj * M.proj * N.proj`, `N.proj - M.proj`, and `N.proj + M.proj`
on `genericPart N M`. -/
theorem restrict_fivePart_genericPart (N M : ClosedSubmodule ℂ H) :
    (N.proj * M.proj * N.proj).restrict
      (p := (genericPart N M).toSubmodule) (q := (genericPart N M).toSubmodule)
      (fivePartFamily_invariant_proj_mul_proj_mul_proj N M 4) =
      (restrictSubspace (genericPart N M) N).proj * (restrictSubspace (genericPart N M) M).proj *
        (restrictSubspace (genericPart N M) N).proj ∧
    (N.proj - M.proj).restrict
      (p := (genericPart N M).toSubmodule) (q := (genericPart N M).toSubmodule)
      (fivePartFamily_invariant_proj_sub_proj N M 4) =
      (restrictSubspace (genericPart N M) N).proj -
        (restrictSubspace (genericPart N M) M).proj ∧
    (N.proj + M.proj).restrict
      (p := (genericPart N M).toSubmodule) (q := (genericPart N M).toSubmodule)
      (fivePartFamily_invariant_proj_add_proj N M 4) =
      (restrictSubspace (genericPart N M) N).proj +
        (restrictSubspace (genericPart N M) M).proj := by
  have hPN := restrictSubspace_proj_eq (genericPart N M) N (genericPart_invariant_proj_left N M)
  have hPM := restrictSubspace_proj_eq (genericPart N M) M (genericPart_invariant_proj_right N M)
  refine ⟨?_, ?_, ?_⟩ <;> { rw [hPN, hPM]; ext x : 1; rfl }

end
end FivePartProps

end PaperLib.ClosedSubmodule

/-! ### Part 2: Canonical Halmos Space, Cosine, and Sine Operators -/

namespace PaperLib.ContinuousLinearMap

section HalmosModelOps
public section
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]

/-- Model Halmos cosine operator `(1 - B * B) * Ring.inverse (1 + B * B)`. -/
@[expose] def halmosModelCos (B : E₀ →L[ℂ] E₀) : E₀ →L[ℂ] E₀ :=
  (1 - B * B) * Ring.inverse (1 + B * B)
theorem halmosModelCos_def (B : E₀ →L[ℂ] E₀) :
    halmosModelCos B = (1 - B * B) * Ring.inverse (1 + B * B) := rfl

/-- Model Halmos sine operator `(2 : ℂ) • (B * Ring.inverse (1 + B * B))`. -/
@[expose] def halmosModelSin (B : E₀ →L[ℂ] E₀) : E₀ →L[ℂ] E₀ :=
  (2 : ℂ) • (B * Ring.inverse (1 + B * B))
theorem halmosModelSin_def (B : E₀ →L[ℂ] E₀) :
    halmosModelSin B = (2 : ℂ) • (B * Ring.inverse (1 + B * B)) := rfl

end
end HalmosModelOps
end PaperLib.ContinuousLinearMap

namespace PaperLib.ClosedSubmodule

section HalmosCosSin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

public section

/-- The canonical Halmos subspace `ker (|N.proj + M.proj - 1| - (N.proj + M.proj - 1))`. -/
@[expose] def halmosSpace (N M : ClosedSubmodule ℂ H) : ClosedSubmodule ℂ H where
  toSubmodule := ((N.proj + M.proj - 1).modulus - (N.proj + M.proj - 1)).ker
  isClosed' := ContinuousLinearMap.isClosed_ker _
theorem halmosSpace_def (N M : ClosedSubmodule ℂ H) :
    halmosSpace N M =
      ⟨((N.proj + M.proj - 1).modulus - (N.proj + M.proj - 1)).ker,
        ContinuousLinearMap.isClosed_ker _⟩ := rfl

@[simp, grind =] theorem mem_halmosSpace_iff (N M : ClosedSubmodule ℂ H) (x : H) :
    x ∈ halmosSpace N M ↔ (N.proj + M.proj - 1).modulus x = (N.proj + M.proj - 1) x := sub_eq_zero

end

private lemma halmos_DE_relations (N M : ClosedSubmodule ℂ H) :
    let D := N.proj + M.proj - 1; let E := N.proj - M.proj
    IsSelfAdjoint D ∧ IsSelfAdjoint E ∧ D * E = -(E * D) ∧ D * D + E * E = 1 ∧
      Commute D D.modulus ∧ Commute D E.modulus ∧ Commute D.modulus E.modulus := by
  set D := N.proj + M.proj - 1; set E := N.proj - M.proj
  have hDsa : IsSelfAdjoint D := (N.proj_selfAdjoint.add M.proj_selfAdjoint).sub (.one _)
  have hEsa : IsSelfAdjoint E := N.proj_selfAdjoint.sub M.proj_selfAdjoint
  have hDE : D * E = -(E * D) := by
    dsimp only [D, E]; noncomm_ring; rw [N.proj_idem, M.proj_idem]; abel
  have hD2E2 : D * D + E * E = 1 := by
    dsimp only [D, E]; noncomm_ring; rw [N.proj_idem, M.proj_idem]; abel
  have hcommDD : Commute D D.modulus := ContinuousLinearMap.commute_modulus_of_commute (by
    rw [hDsa.adjoint_eq, ← ContinuousLinearMap.mul_def]
    exact Commute.mul_right (.refl D) (.refl D))
  have hcommDE : Commute D E.modulus := ContinuousLinearMap.commute_modulus_of_commute (by
    rw [hEsa.adjoint_eq, ← ContinuousLinearMap.mul_def, eq_sub_of_add_eq' hD2E2]
    exact Commute.sub_right (.one_right D) (Commute.mul_right (.refl D) (.refl D)))
  have hDmod2 : D.modulus * D.modulus = D * D := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hDsa.adjoint_eq,
      ContinuousLinearMap.mul_def]
  have hcommDmodEmod : Commute D.modulus E.modulus :=
    ContinuousLinearMap.commute_modulus_of_commute (by
      rw [hEsa.adjoint_eq, ← ContinuousLinearMap.mul_def, eq_sub_of_add_eq' hD2E2, ← hDmod2]
      exact Commute.sub_right (.one_right _) (Commute.mul_right (.refl _) (.refl _)))
  exact ⟨hDsa, hEsa, hDE, hD2E2, hcommDD, hcommDE, hcommDmodEmod⟩

public section

theorem modulus_proj_add_proj_sub_one_mem_halmosSpace (N M : ClosedSubmodule ℂ H) :
    ∀ x ∈ halmosSpace N M, (N.proj + M.proj - 1).modulus x ∈ halmosSpace N M := by
  intro x hx; obtain ⟨_, _, _, _, hcommDD, _, _⟩ := halmos_DE_relations N M
  rw [mem_halmosSpace_iff] at hx ⊢; have h1 := DFunLike.congr_fun hcommDD.eq x
  change (N.proj + M.proj - 1) ((N.proj + M.proj - 1).modulus x) =
    (N.proj + M.proj - 1).modulus ((N.proj + M.proj - 1) x) at h1
  rw [← hx] at h1; exact h1.symm
theorem modulus_proj_sub_proj_mem_halmosSpace (N M : ClosedSubmodule ℂ H) :
    ∀ x ∈ halmosSpace N M, (N.proj - M.proj).modulus x ∈ halmosSpace N M := by
  intro x hx; obtain ⟨_, _, _, _, _, hcommDE, hcommDmodEmod⟩ := halmos_DE_relations N M
  rw [mem_halmosSpace_iff] at hx ⊢
  have h1 := DFunLike.congr_fun hcommDmodEmod.eq x; have h2 := DFunLike.congr_fun hcommDE.eq x
  change (N.proj + M.proj - 1).modulus ((N.proj - M.proj).modulus x) =
    (N.proj - M.proj).modulus ((N.proj + M.proj - 1).modulus x) at h1
  change (N.proj + M.proj - 1) ((N.proj - M.proj).modulus x) =
    (N.proj - M.proj).modulus ((N.proj + M.proj - 1) x) at h2
  rw [h1, hx, ← h2]

/-- The canonical Halmos cosine operator `C = |N.proj + M.proj - 1| |_{halmosSpace N M}`. -/
@[expose] def halmosCos (N M : ClosedSubmodule ℂ H) : halmosSpace N M →L[ℂ] halmosSpace N M :=
  (N.proj + M.proj - 1).modulus.restrict (modulus_proj_add_proj_sub_one_mem_halmosSpace N M)
theorem halmosCos_def (N M : ClosedSubmodule ℂ H) :
    halmosCos N M = (N.proj + M.proj - 1).modulus.restrict
      (modulus_proj_add_proj_sub_one_mem_halmosSpace N M) := rfl

@[simp, grind =] theorem coe_halmosCos_apply (N M : ClosedSubmodule ℂ H) (x : halmosSpace N M) :
    (halmosCos N M x : H) = (N.proj + M.proj - 1).modulus x := rfl

/-- The canonical Halmos sine operator `S = |N.proj - M.proj| |_{halmosSpace N M}`. -/
@[expose] def halmosSin (N M : ClosedSubmodule ℂ H) : halmosSpace N M →L[ℂ] halmosSpace N M :=
  (N.proj - M.proj).modulus.restrict (modulus_proj_sub_proj_mem_halmosSpace N M)
theorem halmosSin_def (N M : ClosedSubmodule ℂ H) :
    halmosSin N M =
      (N.proj - M.proj).modulus.restrict (modulus_proj_sub_proj_mem_halmosSpace N M) := rfl

@[simp, grind =] theorem coe_halmosSin_apply (N M : ClosedSubmodule ℂ H) (x : halmosSpace N M) :
    (halmosSin N M x : H) = (N.proj - M.proj).modulus x := rfl
theorem isSelfAdjoint_halmosCos (N M : ClosedSubmodule ℂ H) : IsSelfAdjoint (halmosCos N M) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    fun x y ↦ (N.proj + M.proj - 1).isSelfAdjoint_modulus.isSymmetric x.1 y.1
theorem isSelfAdjoint_halmosSin (N M : ClosedSubmodule ℂ H) : IsSelfAdjoint (halmosSin N M) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    fun x y ↦ (N.proj - M.proj).isSelfAdjoint_modulus.isSymmetric x.1 y.1
theorem halmosCos_nonneg (N M : ClosedSubmodule ℂ H) : 0 ≤ halmosCos N M :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr <| ContinuousLinearMap.isPositive_def'.mpr
    ⟨isSelfAdjoint_halmosCos N M,
      fun x ↦ (N.proj + M.proj - 1).isPositive_modulus.re_inner_nonneg_left x.1⟩
theorem halmosSin_nonneg (N M : ClosedSubmodule ℂ H) : 0 ≤ halmosSin N M :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr <| ContinuousLinearMap.isPositive_def'.mpr
    ⟨isSelfAdjoint_halmosSin N M,
      fun x ↦ (N.proj - M.proj).isPositive_modulus.re_inner_nonneg_left x.1⟩

end

private lemma norm_proj_add_sub_le_one (N M : ClosedSubmodule ℂ H) :
    ‖N.proj + M.proj - 1‖ ≤ 1 ∧ ‖N.proj - M.proj‖ ≤ 1 := by
  obtain ⟨hDsa, hEsa, _, hD2E2, _, _, _⟩ := halmos_DE_relations N M
  have hsq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H) : ⟪x, (T * T) x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
    change ⟪x, T (T x)⟫_ℂ = _; rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
  have hnorm (x : H) : ‖(N.proj + M.proj - 1) x‖ ^ 2 + ‖(N.proj - M.proj) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hsum : ⟪x, ((N.proj + M.proj - 1) * (N.proj + M.proj - 1) +
        (N.proj - M.proj) * (N.proj - M.proj)) x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [hD2E2, one_apply_eq_self]
    rw [add_apply, inner_add_right, hsq hDsa, hsq hEsa] at hsum
    simpa only [map_add, inner_self_eq_norm_sq] using congrArg RCLike.re hsum
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  · rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [hnorm x, sq_nonneg ‖(N.proj - M.proj) x‖])
  · rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [hnorm x, sq_nonneg ‖(N.proj + M.proj - 1) x‖])

public section

theorem halmosCos_le_one (N M : ClosedSubmodule ℂ H) : halmosCos N M ≤ 1 :=
  ((ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg (halmosCos_nonneg N M) zero_le_one).mp
    ((ContinuousLinearMap.norm_restrict_le _ _).trans
      (by rw [ContinuousLinearMap.norm_modulus]; exact (norm_proj_add_sub_le_one N M).1))).trans_eq
    (one_smul ℝ 1)

theorem halmosSin_le_one (N M : ClosedSubmodule ℂ H) : halmosSin N M ≤ 1 :=
  ((ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg (halmosSin_nonneg N M) zero_le_one).mp
    ((ContinuousLinearMap.norm_restrict_le _ _).trans
      (by rw [ContinuousLinearMap.norm_modulus]; exact (norm_proj_add_sub_le_one N M).2))).trans_eq
    (one_smul ℝ 1)

theorem commute_halmosCos_halmosSin (N M : ClosedSubmodule ℂ H) :
    Commute (halmosCos N M) (halmosSin N M) := by
  obtain ⟨_, _, _, _, _, _, hcomm⟩ := halmos_DE_relations N M
  ext x : 2; exact DFunLike.congr_fun hcomm.eq x.1

theorem halmosCos_sq_add_halmosSin_sq (N M : ClosedSubmodule ℂ H) :
    halmosCos N M ^ 2 + halmosSin N M ^ 2 = 1 := by
  obtain ⟨hDsa, hEsa, _, hD2E2, _, _, _⟩ := halmos_DE_relations N M
  have hmod {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : T.modulus * T.modulus = T * T := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hT.adjoint_eq,
      ContinuousLinearMap.mul_def]
  ext x : 2
  change ((N.proj + M.proj - 1).modulus * (N.proj + M.proj - 1).modulus) x.1 +
    ((N.proj - M.proj).modulus * (N.proj - M.proj).modulus) x.1 = x.1
  rw [hmod hDsa, hmod hEsa]; exact DFunLike.congr_fun hD2E2 x.1

end

private lemma ker_proj_add_proj_sub_one_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {N M : ClosedSubmodule ℂ E}
    (hgen : IsInGenericPosition N M) : (N.proj + M.proj - 1).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have hx' : N.proj x + M.proj x = x := sub_eq_zero.mp (show (N.proj + M.proj - 1) x = 0 from hx)
  have hPx : N.proj x = Mᗮ.proj x := by rw [M.proj_orthogonal_apply]; exact eq_sub_of_add_eq hx'
  have hmem1 : N.proj x ∈ Mᗮ ⊓ N := ⟨hPx ▸ Mᗮ.proj_apply_mem _, N.proj_apply_mem _⟩
  rw [hgen.2.2.1, ClosedSubmodule.mem_bot] at hmem1
  have hmem2 : x ∈ Nᗮ ⊓ M := ⟨(N.proj_apply_eq_zero_iff).mp hmem1,
    (M.proj_apply_eq_self_iff).mp (by rw [hmem1, zero_add] at hx'; exact hx')⟩
  rwa [hgen.2.1, ClosedSubmodule.mem_bot] at hmem2

private lemma ker_proj_sub_proj_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {N M : ClosedSubmodule ℂ E}
    (hgen : IsInGenericPosition N M) : (N.proj - M.proj).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have hx' : N.proj x = M.proj x := sub_eq_zero.mp (show (N.proj - M.proj) x = 0 from hx)
  have hmem1 : N.proj x ∈ N ⊓ M := ⟨N.proj_apply_mem _, hx' ▸ M.proj_apply_mem _⟩
  rw [hgen.1, ClosedSubmodule.mem_bot] at hmem1
  have hmem2 : x ∈ Mᗮ ⊓ Nᗮ :=
    ⟨(M.proj_apply_eq_zero_iff).mp (hx'.symm.trans hmem1), (N.proj_apply_eq_zero_iff).mp hmem1⟩
  rwa [hgen.2.2.2, ClosedSubmodule.mem_bot] at hmem2

public section

theorem ker_halmosCos_of_isInGenericPosition {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) : (halmosCos N M).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; apply Subtype.ext
  have hx0 : (x : H) ∈ (N.proj + M.proj - 1).modulus.ker :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  rwa [ContinuousLinearMap.ker_modulus, ker_proj_add_proj_sub_one_eq_bot hgen,
    Submodule.mem_bot] at hx0

theorem ker_halmosSin_of_isInGenericPosition {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) : (halmosSin N M).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; apply Subtype.ext
  have hx0 : (x : H) ∈ (N.proj - M.proj).modulus.ker :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  rwa [ContinuousLinearMap.ker_modulus, ker_proj_sub_proj_eq_bot hgen, Submodule.mem_bot] at hx0

end

private lemma halmosSpace_orthogonal_eq {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    (halmosSpace N M)ᗮ =
      ⟨((N.proj + M.proj - 1).modulus + (N.proj + M.proj - 1)).ker,
        ContinuousLinearMap.isClosed_ker _⟩ := by
  set D := N.proj + M.proj - 1
  set Hneg : ClosedSubmodule ℂ H := ⟨(D.modulus + D).ker, ContinuousLinearMap.isClosed_ker _⟩
  set L : ClosedSubmodule ℂ H := ⟨(D.modulus + D).range.topologicalClosure, isClosed_closure⟩
  obtain ⟨hDsa, _, _, _, hcommD, _, _⟩ := halmos_DE_relations N M
  have hDmod_sq : D.modulus * D.modulus = D * D := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hDsa.adjoint_eq,
      ContinuousLinearMap.mul_def]
  have hL_orth : Lᗮ = Hneg := by
    apply ClosedSubmodule.toSubmodule_injective
    change ((D.modulus + D).range.topologicalClosure)ᗮ = (D.modulus + D).ker
    rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range,
      (D.isSelfAdjoint_modulus.add hDsa).adjoint_eq]
  have hL_le : L ≤ halmosSpace N M := Submodule.topologicalClosure_minimal _ (by
    rintro _ ⟨z, rfl⟩; exact DFunLike.congr_fun (show (D.modulus - D) * (D.modulus + D) = 0 by
      rw [sub_mul, mul_add, mul_add, hDmod_sq, hcommD.eq]; abel) z) (halmosSpace N M).isClosed
  have hdisj : halmosSpace N M ⊓ Lᗮ = ⊥ := by
    rw [hL_orth, eq_bot_iff]; intro w hw; obtain ⟨hw0, hw1⟩ := ClosedSubmodule.mem_inf.mp hw
    have hwker : w ∈ D.ker := by
      rw [← ContinuousLinearMap.ker_modulus]
      exact (smul_eq_zero.mp (show (2 : ℂ) • D.modulus w = 0 by
        rw [two_smul, show D.modulus w + D.modulus w = (D.modulus w - D w) + (D.modulus w + D w)
          by abel, show D.modulus w - D w = 0 from hw0, show D.modulus w + D w = 0 from hw1,
          add_zero])).resolve_left two_ne_zero
    rwa [ker_proj_add_proj_sub_one_eq_bot hgen, Submodule.mem_bot] at hwker
  have hH₀_eq_L : halmosSpace N M = L := le_antisymm (fun x hx ↦ by
    have hsub : Lᗮ.proj x ∈ halmosSpace N M ⊓ Lᗮ := ClosedSubmodule.mem_inf.mpr ⟨by
      rw [ClosedSubmodule.proj_orthogonal_apply]
      exact (halmosSpace N M).sub_mem hx (hL_le (L.proj_apply_mem x)), Lᗮ.proj_apply_mem x⟩
    rw [hdisj, ClosedSubmodule.mem_bot, ClosedSubmodule.proj_apply_eq_zero_iff,
      ClosedSubmodule.orthogonal_orthogonal_eq] at hsub; exact hsub) hL_le
  rw [hH₀_eq_L, hL_orth]

private lemma halmos_J_properties {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) :
    let E := N.proj - M.proj; let D := N.proj + M.proj - 1; let J := E.factorThru E.modulus
    J ∘L E.modulus = E ∧ E.modulus ∘L J = E ∧ J ∘L J = 1 ∧ (∀ x, ‖J x‖ = ‖x‖) ∧
      J ∘L D = -(D ∘L J) ∧ J ∘L D.modulus = D.modulus ∘L J := by
  intro E D J
  obtain ⟨hDsa, hEsa, hDE, _, _, hcommDE, hcommDmodEmod⟩ := halmos_DE_relations N M
  have hkerE := ker_proj_sub_proj_eq_bot hgen; have hDE' : D * E = -(E * D) := hDE
  have hE_comm_Dmod : Commute E D.modulus := ContinuousLinearMap.commute_modulus_of_commute (by
    rw [hDsa.adjoint_eq, ← ContinuousLinearMap.mul_def]; dsimp only [D, E] at hDE' ⊢
    calc E * (D * D) = (E * D) * D := (mul_assoc _ _ _).symm
      _ = (-(D * E)) * D := by rw [neg_eq_iff_eq_neg.mp hDE'.symm]
      _ = -(D * -(D * E)) := by rw [neg_mul, mul_assoc, neg_eq_iff_eq_neg.mp hDE'.symm]
      _ = (D * D) * E := by rw [mul_neg, neg_neg, mul_assoc])
  have hE_comm_Emod : Commute E E.modulus :=
    ContinuousLinearMap.commute_modulus_of_commute (by
      rw [hEsa.adjoint_eq, ← ContinuousLinearMap.mul_def]; exact .mul_right (.refl E) (.refl E))
  have hnormE (x : H) : ‖E x‖ = ‖E.modulus x‖ := (E.norm_modulus_apply x).symm
  have hJEmod : J ∘L E.modulus = E :=
    ContinuousLinearMap.factorThru_comp ⟨1, fun x ↦ by rw [one_mul, hnormE x]⟩
  have hEmod_dense : E.modulus.range.topologicalClosure = ⊤ := by
    rw [ContinuousLinearMap.topologicalClosure_range_modulus, hkerE,
      Submodule.bot_orthogonal_eq_top]
  have hJadjJ : J† ∘L J = 1 := by
    rw [ContinuousLinearMap.adjoint_factorThru_comp_factorThru hnormE]
    ext x; exact Submodule.starProjection_eq_self_iff.mpr (by rw [hEmod_dense]; trivial)
  have hE_adj : E.adjoint = E := hEsa.adjoint_eq
  have hEmodJadj : E.modulus ∘L J† = E := by
    have h1 := congrArg ContinuousLinearMap.adjoint hJEmod
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_modulus, hE_adj] at h1
    exact h1
  have hJadj : J† = J := by
    have hinj : Function.Injective E.modulus :=
      LinearMap.ker_eq_bot.mp (by rw [ContinuousLinearMap.ker_modulus, hkerE])
    have hcomp : E.modulus ∘L (J† ∘L E.modulus) = E.modulus ∘L (J ∘L E.modulus) := by
      rw [← ContinuousLinearMap.comp_assoc, hEmodJadj, hJEmod]; exact hE_comm_Emod.eq
    refine ContinuousLinearMap.eq_factorThru (by
      ext x; exact (hinj (DFunLike.congr_fun hcomp x)).trans (DFunLike.congr_fun hJEmod x))
      fun y hy ↦ by
        rw [ContinuousLinearMap.orthogonal_range_modulus, hkerE, Submodule.mem_bot] at hy
        rw [hy, map_zero]
  have hJJ : J ∘L J = 1 := by simpa only [hJadj] using hJadjJ
  have hEmodJ : E.modulus ∘L J = E := by simpa only [hJadj] using hEmodJadj
  have hdense (A₁ A₂ : H →L[ℂ] H) (hA : A₁ ∘L E.modulus = A₂ ∘L E.modulus) : A₁ = A₂ := by
    have heqOn : Set.EqOn A₁ A₂ (E.modulus.range : Set H) := by
      rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hA x
    ext y; exact heqOn.closure A₁.continuous A₂.continuous
      (by rw [← Submodule.topologicalClosure_coe, hEmod_dense]; trivial)
  have hDE_comm : D ∘L E.modulus = E.modulus ∘L D := hcommDE.eq
  have hDmodE_comm : D.modulus ∘L E.modulus = E.modulus ∘L D.modulus := hcommDmodEmod.eq
  have hJD : J ∘L D = -(D ∘L J) := hdense _ _ <| by
    calc (J ∘L D) ∘L E.modulus = J ∘L (E.modulus ∘L D) := by
          rw [ContinuousLinearMap.comp_assoc, hDE_comm]
      _ = -(D ∘L E) := by
          rw [← ContinuousLinearMap.comp_assoc, hJEmod, ← ContinuousLinearMap.mul_def,
            ← ContinuousLinearMap.mul_def, hDE, neg_neg]
      _ = (-(D ∘L J)) ∘L E.modulus := by
          rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, hJEmod]
  have hJDmod : J ∘L D.modulus = D.modulus ∘L J := hdense _ _ <| by
    calc (J ∘L D.modulus) ∘L E.modulus = J ∘L (E.modulus ∘L D.modulus) := by
          rw [ContinuousLinearMap.comp_assoc, hDmodE_comm]
      _ = D.modulus ∘L E := by rw [← ContinuousLinearMap.comp_assoc, hJEmod]; exact hE_comm_Dmod.eq
      _ = (D.modulus ∘L J) ∘L E.modulus := by rw [ContinuousLinearMap.comp_assoc, hJEmod]
  have hJnorm (x : H) : ‖J x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h : ⟪J x, J x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hJadjJ]; rfl
    simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re h
  exact ⟨hJEmod, hEmodJ, hJJ, hJnorm, hJD, hJDmod⟩

private def halmosDirectUnitary {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) :
    WithLp 2 (halmosSpace N M × halmosSpace N M) ≃ₗᵢ[ℂ] H :=
  let H₀ := halmosSpace N M; let E := N.proj - M.proj; let J := E.factorThru E.modulus
  have hJ := halmos_J_properties hgen; have hHneg := halmosSpace_orthogonal_eq hgen
  have hJDmod (x : H) :
      (N.proj + M.proj - 1).modulus (J x) = J ((N.proj + M.proj - 1).modulus x) :=
    (DFunLike.congr_fun hJ.2.2.2.2.2 x).symm
  have hJD (x : H) : (N.proj + M.proj - 1) (J x) = -J ((N.proj + M.proj - 1) x) :=
    neg_eq_iff_eq_neg.mp (DFunLike.congr_fun hJ.2.2.2.2.1 x).symm
  have hpos : ∀ u ∈ H₀, J u ∈ H₀ᗮ := fun u hu ↦ by
    rw [hHneg]; change (N.proj + M.proj - 1).modulus (J u) + (N.proj + M.proj - 1) (J u) = 0
    rw [hJDmod, hJD, ← sub_eq_add_neg, ← map_sub,
      show (N.proj + M.proj - 1).modulus u - (N.proj + M.proj - 1) u = 0 from hu, map_zero]
  have hneg : ∀ v ∈ H₀ᗮ, J v ∈ H₀ := fun v hv ↦ by
    rw [hHneg] at hv; rw [mem_halmosSpace_iff, hJDmod, hJD, ← sub_eq_zero, sub_neg_eq_add,
      ← map_add, show (N.proj + M.proj - 1).modulus v + (N.proj + M.proj - 1) v = 0 from hv,
      map_zero]
  let fwd : WithLp 2 (H₀ × H₀) →L[ℂ] H :=
    H₀.toSubmodule.subtypeL ∘L WithLp.fstL 2 ℂ H₀ H₀ +
      J ∘L H₀.toSubmodule.subtypeL ∘L WithLp.sndL 2 ℂ H₀ H₀
  { toLinearEquiv :=
      { toLinearMap := fwd.toLinearMap
        invFun := fun w ↦ WithLp.toLp 2
          (⟨H₀.proj w, H₀.proj_apply_mem w⟩, ⟨J (H₀ᗮ.proj w), hneg _ (H₀ᗮ.proj_apply_mem w)⟩)
        left_inv := fun v ↦ by
          have hJJx (x : H) : J (J x) = x := DFunLike.congr_fun hJ.2.2.1 x
          refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · change H₀.proj ((v.fst : H) + J (v.snd : H)) = (v.fst : H)
            rw [map_add, (H₀.proj_apply_eq_self_iff).mpr v.fst.2,
              (H₀.proj_apply_eq_zero_iff).mpr (hpos _ v.snd.2), add_zero]
          · change J (H₀ᗮ.proj ((v.fst : H) + J (v.snd : H))) = (v.snd : H)
            rw [map_add, (H₀ᗮ.proj_apply_eq_zero_iff).mpr
                (by rw [ClosedSubmodule.orthogonal_orthogonal_eq]; exact v.fst.2),
              (H₀ᗮ.proj_apply_eq_self_iff).mpr (hpos _ v.snd.2), zero_add, hJJx]
        right_inv := fun w ↦ by
          have hJJx : J (J (H₀ᗮ.proj w)) = H₀ᗮ.proj w := DFunLike.congr_fun hJ.2.2.1 (H₀ᗮ.proj w)
          change H₀.proj w + J (J (H₀ᗮ.proj w)) = w
          rw [hJJx, H₀.proj_orthogonal_apply, add_sub_cancel] }
    norm_map' := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      change ‖(v.fst : H) + J (v.snd : H)‖ ^ 2 = ‖v‖ ^ 2
      have horth : ⟪(v.fst : H), J (v.snd : H)⟫_ℂ = 0 :=
        (H₀.mem_orthogonal (J (v.snd : H))).mp (hpos _ v.snd.2) v.fst v.fst.2
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
        hJ.2.2.2.1, WithLp.prod_norm_sq_eq_of_L2]; rfl }

private def symmetryToEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : E →L[ℂ] E) (hVsa : IsSelfAdjoint V) (hV2 : V * V = 1) : E ≃ₗᵢ[ℂ] E :=
  { toLinearEquiv :=
      { toLinearMap := V.toLinearMap, invFun := V,
        left_inv := fun x ↦ DFunLike.congr_fun hV2 x,
        right_inv := fun x ↦ DFunLike.congr_fun hV2 x }
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have h : ⟪V x, V x⟫_ℂ = ⟪x, x⟫_ℂ :=
        calc ⟪V x, V x⟫_ℂ = ⟪x, V.adjoint (V x)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right V x (V x)).symm
          _ = ⟪x, (V * V) x⟫_ℂ := by rw [hVsa.adjoint_eq]; rfl
          _ = ⟪x, x⟫_ℂ := by rw [hV2, one_apply_eq_self]
      change ‖V x‖ ^ 2 = ‖x‖ ^ 2; simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re h }

private def blockOpRotation {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [CompleteSpace E₀] {a b : E₀ →L[ℂ] E₀} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hab : Commute a b) (hsum : a * a + b * b = 1) :
    WithLp 2 (E₀ × E₀) ≃ₗᵢ[ℂ] WithLp 2 (E₀ × E₀) :=
  let WOp := ContinuousLinearMap.blockOp a (-b) b a
  have hW_adj : WOp.adjoint = ContinuousLinearMap.blockOp a b (-b) a := by
    rw [ContinuousLinearMap.adjoint_blockOp, ha.adjoint_eq, hb.adjoint_eq, map_neg, hb.adjoint_eq]
  have hW_l : WOp.adjoint * WOp = 1 := by
    rw [hW_adj, ContinuousLinearMap.mul_def, ContinuousLinearMap.blockOp_comp_blockOp]
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, neg_neg]
    simp only [← ContinuousLinearMap.mul_def, hab.eq, neg_add_cancel, add_comm (b * b), hsum,
      ContinuousLinearMap.blockOp_one]
  have hW_r : WOp * WOp.adjoint = 1 := by
    rw [hW_adj, ContinuousLinearMap.mul_def, ContinuousLinearMap.blockOp_comp_blockOp]
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, neg_neg]
    simp only [← ContinuousLinearMap.mul_def, hab.eq, add_neg_cancel, add_comm (b * b), hsum,
      ContinuousLinearMap.blockOp_one]
  { toLinearEquiv :=
      { toLinearMap := WOp.toLinearMap, invFun := WOp.adjoint,
        left_inv := fun x ↦ DFunLike.congr_fun hW_l x,
        right_inv := fun x ↦ DFunLike.congr_fun hW_r x }
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have h : ⟪WOp x, WOp x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.mul_def, hW_l, one_apply_eq_self]
      change ‖WOp x‖ ^ 2 = ‖x‖ ^ 2; simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re h }

private lemma blockOpRotation_conj {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {a b : E₀ →L[ℂ] E₀} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) (hab : Commute a b) (hsum : a * a + b * b = 1)
    (T : WithLp 2 (E₀ × E₀) →L[ℂ] WithLp 2 (E₀ × E₀)) :
    (blockOpRotation ha hb hab hsum).conjStarAlgEquiv T =
      ContinuousLinearMap.blockOp a (-b) b a ∘L T ∘L
        (ContinuousLinearMap.blockOp a (-b) b a).adjoint := rfl

private lemma isPositive_mul_of_commute {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E}
    (hA : A.IsPositive) (hB : B.IsPositive) (hcomm : Commute A B) : (A * B).IsPositive := by
  have hA0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA
  set R : E →L[ℂ] E := CFC.sqrt A
  have hRsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
  have hRR : R ∘L R = A := CFC.sqrt_mul_sqrt_self A hA0
  have hcommR : Commute R B := hcomm.cfcₙ_nnreal NNReal.sqrt
  have hAB : A * B = R ∘L B ∘L R.adjoint := by
    rw [hRsa.adjoint_eq]; nth_rw 1 [← hRR]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def R B, hcommR.eq, ContinuousLinearMap.mul_def]
  rw [hAB]; exact hB.conj_adjoint R

private lemma blockOpRotation_diag_aux {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {c₁ c₂ C S C2 : E₀ →L[ℂ] E₀}
    (hc₁_sa : IsSelfAdjoint c₁) (hc₂_sa : IsSelfAdjoint c₂) (hc₁₂ : Commute c₁ c₂)
    (hc_sum : c₁ * c₁ + c₂ * c₂ = 1) (hc₁_sq : c₁ * c₁ = (2 : ℝ)⁻¹ • (1 + C))
    (hc₂_sq : c₂ * c₂ = (2 : ℝ)⁻¹ • (1 - C)) (hc_prod : c₁ * c₂ = (2 : ℝ)⁻¹ • S)
    (hC1 : Commute c₁ C2) (hC2 : Commute c₂ C2) :
    ∃ W₀ : WithLp 2 (E₀ × E₀) ≃ₗᵢ[ℂ] WithLp 2 (E₀ × E₀),
      W₀.symm.conjStarAlgEquiv ((2 : ℂ)⁻¹ • ContinuousLinearMap.blockOp (1 + C) S S (1 - C)) =
        ContinuousLinearMap.blockOp 1 0 0 0 ∧
      W₀.symm.conjStarAlgEquiv (ContinuousLinearMap.blockOp C2 0 0 C2) =
        ContinuousLinearMap.blockOp C2 0 0 C2 := by
  let WOp := ContinuousLinearMap.blockOp c₁ (-c₂) c₂ c₁
  let W₀ := blockOpRotation hc₁_sa hc₂_sa hc₁₂ hc_sum
  have hW_l : WOp.adjoint ∘L WOp = 1 := by ext p; exact W₀.left_inv p
  have hblk : WOp ∘L ContinuousLinearMap.blockOp 1 0 0 0 ∘L WOp.adjoint =
      (2 : ℂ)⁻¹ • ContinuousLinearMap.blockOp (1 + C) S S (1 - C) := by
    rw [← ContinuousLinearMap.blockOp_smul]; ext p; apply WithLp.ofLp_injective 2
    rw [ContinuousLinearMap.adjoint_blockOp, hc₁_sa.adjoint_eq, hc₂_sa.adjoint_eq, map_neg,
      hc₂_sa.adjoint_eq]
    have hhalf (A : E₀ →L[ℂ] E₀) : (2 : ℂ)⁻¹ • A = (2 : ℝ)⁻¹ • A := by
      rw [show (2 : ℂ)⁻¹ = algebraMap ℝ ℂ (2 : ℝ)⁻¹ by norm_num, algebraMap_smul]
    simp only [WOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.blockOp_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, neg_apply, zero_apply, add_zero]
    refine Prod.ext ?_ ?_
    · change c₁ (c₁ p.fst + c₂ p.snd) + -(c₂ 0) =
        ((2 : ℂ)⁻¹ • (1 + C)) p.fst + ((2 : ℂ)⁻¹ • S) p.snd
      rw [map_zero, neg_zero, add_zero, map_add, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, hhalf, hhalf, hc₁_sq, hc_prod]
    · change c₂ (c₁ p.fst + c₂ p.snd) + c₁ 0 =
        ((2 : ℂ)⁻¹ • S) p.fst + ((2 : ℂ)⁻¹ • (1 - C)) p.snd
      rw [map_zero, add_zero, map_add, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, hc₁₂.symm.eq, hhalf, hhalf, hc_prod, hc₂_sq]
  have hcomm : ContinuousLinearMap.blockOp C2 0 0 C2 ∘L WOp =
      WOp ∘L ContinuousLinearMap.blockOp C2 0 0 C2 := by
    ext p; apply WithLp.ofLp_injective 2
    simp only [WOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.blockOp_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, zero_add, neg_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [map_add, map_neg]; change (C2 * c₁) p.fst + -(C2 * c₂) p.snd =
        (c₁ * C2) p.fst + -(c₂ * C2) p.snd; rw [hC1.eq, hC2.eq]
    · rw [map_add]; change (C2 * c₂) p.fst + (C2 * c₁) p.snd = (c₂ * C2) p.fst + (c₁ * C2) p.snd
      rw [hC2.eq, hC1.eq]
  refine ⟨W₀, ?_, ?_⟩
  · change WOp.adjoint ∘L _ ∘L WOp = _; rw [← hblk]; ext p
    simp only [ContinuousLinearMap.comp_apply]
    have hp := DFunLike.congr_fun hW_l p; simp only [ContinuousLinearMap.comp_apply] at hp
    rw [hp]; exact DFunLike.congr_fun hW_l _
  · change WOp.adjoint ∘L _ ∘L WOp = _; rw [hcomm]; ext p
    simp only [ContinuousLinearMap.comp_apply]; exact DFunLike.congr_fun hW_l _

private lemma commute_sqrt_left {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {A B : E₀ →L[ℂ] E₀} (h : Commute A B) :
    Commute (CFC.sqrt A) B := Commute.cfcₙ_nnreal h NNReal.sqrt

private lemma commute_sqrt_sqrt {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {A B : E₀ →L[ℂ] E₀} (h : Commute A B) :
    Commute (CFC.sqrt A) (CFC.sqrt B) := by
  have h1 : Commute B (CFC.sqrt A) := (Commute.cfcₙ_nnreal h NNReal.sqrt).symm
  exact (Commute.cfcₙ_nnreal h1 NNReal.sqrt).symm

private lemma exists_halmosBlock_diagonalizer {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {C S : E₀ →L[ℂ] E₀}
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hS0 : 0 ≤ S) (hC2S2 : C ^ 2 + S ^ 2 = 1) :
    ∃ W₀ : WithLp 2 (E₀ × E₀) ≃ₗᵢ[ℂ] WithLp 2 (E₀ × E₀),
      W₀.symm.conjStarAlgEquiv ((2 : ℂ)⁻¹ • ContinuousLinearMap.blockOp (1 + C) S S (1 - C)) =
        ContinuousLinearMap.blockOp 1 0 0 0 ∧
      W₀.symm.conjStarAlgEquiv (ContinuousLinearMap.blockOp (C ^ 2) 0 0 (C ^ 2)) =
        ContinuousLinearMap.blockOp (C ^ 2) 0 0 (C ^ 2) := by
  let A₁ : E₀ →L[ℂ] E₀ := (2 : ℝ)⁻¹ • (1 + C); let A₂ : E₀ →L[ℂ] E₀ := (2 : ℝ)⁻¹ • (1 - C)
  have hc1 : 0 ≤ A₁ := smul_nonneg (by norm_num) (add_nonneg zero_le_one hC0)
  have hc2 : 0 ≤ A₂ := smul_nonneg (by norm_num) (sub_nonneg.mpr hC1)
  have h1addC : Commute A₁ C := ((Commute.one_left C).add_left (.refl C)).smul_left (2 : ℝ)⁻¹
  have h1subC : Commute A₂ C := ((Commute.one_left C).sub_left (.refl C)).smul_left (2 : ℝ)⁻¹
  have h12 : Commute A₁ A₂ := ((Commute.sub_right (.one_right _)
    ((Commute.one_left C).add_left (.refl C))).smul_left (2 : ℝ)⁻¹).smul_right (2 : ℝ)⁻¹
  have hex : ∃ c₁ c₂ : E₀ →L[ℂ] E₀, IsSelfAdjoint c₁ ∧ IsSelfAdjoint c₂ ∧ Commute c₁ c₂ ∧
      c₁ * c₁ + c₂ * c₂ = 1 ∧ c₁ * c₁ = A₁ ∧ c₂ * c₂ = A₂ ∧ c₁ * c₂ = (2 : ℝ)⁻¹ • S ∧
      Commute c₁ (C ^ 2) ∧ Commute c₂ (C ^ 2) := by
    let c₁ := CFC.sqrt A₁; let c₂ := CFC.sqrt A₂
    have hc₁_sq : c₁ * c₁ = A₁ := CFC.sqrt_mul_sqrt_self A₁ hc1
    have hc₂_sq : c₂ * c₂ = A₂ := CFC.sqrt_mul_sqrt_self A₂ hc2
    have hc₁₂ : Commute c₁ c₂ := commute_sqrt_sqrt h12
    have hc_sum : c₁ * c₁ + c₂ * c₂ = 1 := by
      rw [hc₁_sq, hc₂_sq]; dsimp only [A₁, A₂]; rw [← smul_add,
        show (1 + C) + (1 - C) = (2 : ℝ) • (1 : E₀ →L[ℂ] E₀) by rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hc_prod : c₁ * c₂ = (2 : ℝ)⁻¹ • S := by
      have hprod0 : 0 ≤ c₁ * c₂ := ContinuousLinearMap.nonneg_iff_isPositive.mpr <|
        isPositive_mul_of_commute
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A₁))
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A₂)) hc₁₂
      have hdiff : ((1 : E₀ →L[ℂ] E₀) + C) * (1 - C) = 1 - C ^ 2 := by noncomm_ring
      have hsq : (c₁ * c₂) * (c₁ * c₂) = ((2 : ℝ)⁻¹ • S) * ((2 : ℝ)⁻¹ • S) := by
        calc (c₁ * c₂) * (c₁ * c₂) = c₁ * (c₂ * c₁) * c₂ := by simp only [mul_assoc]
          _ = (c₁ * c₁) * (c₂ * c₂) := by rw [hc₁₂.symm.eq]; simp only [mul_assoc]
          _ = ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) • (1 - C ^ 2) := by
              rw [hc₁_sq, hc₂_sq]; dsimp only [A₁, A₂]
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, hdiff]
          _ = ((2 : ℝ)⁻¹ • S) * ((2 : ℝ)⁻¹ • S) := by
              rw [← eq_sub_of_add_eq' hC2S2, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      exact (CFC.mul_self_eq_mul_self_iff (c₁ * c₂) ((2 : ℝ)⁻¹ • S)
        hprod0 (smul_nonneg (by norm_num) hS0)).mp hsq
    exact ⟨c₁, c₂,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A₁)).isSelfAdjoint,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A₂)).isSelfAdjoint, hc₁₂,
      hc_sum, hc₁_sq, hc₂_sq, hc_prod, (commute_sqrt_left h1addC).pow_right 2,
      (commute_sqrt_left h1subC).pow_right 2⟩
  obtain ⟨c₁, c₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hex
  exact blockOpRotation_diag_aux h1 h2 h3 h4 h5 h6 h7 h8 h9

public section

/-- **Halmos Block Conjugation for Generic Pairs.** For `IsInGenericPosition N M`, there exist
unitary equivalences `U, W : WithLp 2 (halmosSpace N M × halmosSpace N M) ≃ₗᵢ[ℂ] H` conjugating
`N.proj + M.proj`, `N.proj - M.proj`, and `N.proj * M.proj * N.proj` to their canonical block
forms in terms of `halmosCos N M` and `halmosSin N M`. -/
theorem exists_unitary_halmosBlock_of_isInGenericPosition {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    ∃ (U W : WithLp 2 (halmosSpace N M × halmosSpace N M) ≃ₗᵢ[ℂ] H),
      U.symm.conjStarAlgEquiv (N.proj + M.proj) =
        ContinuousLinearMap.blockOp (1 + halmosCos N M) 0 0 (1 - halmosCos N M) ∧
      U.symm.conjStarAlgEquiv (N.proj - M.proj) =
        ContinuousLinearMap.blockOp 0 (halmosSin N M) (halmosSin N M) 0 ∧
      W.symm.conjStarAlgEquiv (N.proj * M.proj * N.proj) =
        ContinuousLinearMap.blockOp (halmosCos N M ^ 2) 0 0 0 := by
  let H₀ := halmosSpace N M; let C := halmosCos N M; let S := halmosSin N M
  let U := halmosDirectUnitary hgen; let J := (N.proj - M.proj).factorThru (N.proj - M.proj).modulus
  have hJ := halmos_J_properties hgen
  have hU_apply (p : WithLp 2 (H₀ × H₀)) : U p = (p.fst : H) + J (p.snd : H) := rfl
  have hDU (p : WithLp 2 (H₀ × H₀)) :
      (N.proj + M.proj - 1) (U p) = U (WithLp.toLp 2 (C p.fst, -C p.snd)) := by
    have h1 : (N.proj + M.proj - 1) p.fst.1 = (C p.fst : H) :=
      ((mem_halmosSpace_iff N M p.fst.1).mp p.fst.2).symm
    have h2 : (N.proj + M.proj - 1) p.snd.1 = (C p.snd : H) :=
      ((mem_halmosSpace_iff N M p.snd.1).mp p.snd.2).symm
    have hDJ : (N.proj + M.proj - 1) (J p.snd.1) = -J ((N.proj + M.proj - 1) p.snd.1) :=
      neg_eq_iff_eq_neg.mp (DFunLike.congr_fun hJ.2.2.2.2.1 p.snd.1).symm
    rw [hU_apply, map_add, h1, hDJ, h2]; apply Eq.symm; rw [hU_apply]
    change (C p.fst : H) + J ((-C p.snd : H₀) : H) = (C p.fst : H) + -J (C p.snd : H)
    rw [Submodule.coe_neg, map_neg]
  have hEU (p : WithLp 2 (H₀ × H₀)) :
      (N.proj - M.proj) (U p) = U (WithLp.toLp 2 (S p.snd, S p.fst)) := by
    have h1 : (N.proj - M.proj) p.fst.1 = J (S p.fst : H) := (DFunLike.congr_fun hJ.1 p.fst.1).symm
    have h2 : (N.proj - M.proj) (J p.snd.1) = (S p.snd : H) :=
      (congrArg (· (J p.snd.1)) hJ.2.1).symm.trans
        (congrArg (N.proj - M.proj).modulus (DFunLike.congr_fun hJ.2.2.1 _))
    rw [hU_apply, map_add, h1, h2, add_comm]; rfl
  have hU_add : U.symm.conjStarAlgEquiv (N.proj + M.proj) =
      ContinuousLinearMap.blockOp (1 + C) 0 0 (1 - C) := by
    ext p
    have hD_add : (N.proj + M.proj) (U p) = U p + (N.proj + M.proj - 1) (U p) := by
      change N.proj (U p) + M.proj (U p) = U p + (N.proj (U p) + M.proj (U p) - U p); abel
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm, hD_add,
      hDU p, ← map_add, U.symm_apply_apply]
    refine WithLp.ofLp_injective 2 (Prod.ext (by simp [add_apply]) (by simp [sub_eq_add_neg]))
  have hU_sub : U.symm.conjStarAlgEquiv (N.proj - M.proj) =
      ContinuousLinearMap.blockOp 0 S S 0 := by
    ext p; rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
      hEU p, U.symm_apply_apply]; simp
  obtain ⟨W₀, hW₀_P, hW₀_D⟩ := exists_halmosBlock_diagonalizer (halmosCos_nonneg N M)
    (halmosCos_le_one N M) (halmosSin_nonneg N M) (halmosCos_sq_add_halmosSin_sq N M)
  have hP_conj : U.symm.conjStarAlgEquiv N.proj =
      (2 : ℂ)⁻¹ • ContinuousLinearMap.blockOp (1 + C) S S (1 - C) := by
    have hc := congrArg U.symm.conjStarAlgEquiv
      (show (2 : ℂ) • N.proj = (N.proj + M.proj) + (N.proj - M.proj) by rw [two_smul]; abel)
    rw [map_smul, map_add, hU_add, hU_sub, ← ContinuousLinearMap.blockOp_add] at hc
    calc U.symm.conjStarAlgEquiv N.proj
        = (2 : ℂ)⁻¹ • ((2 : ℂ) • U.symm.conjStarAlgEquiv N.proj) :=
          (inv_smul_smul₀ two_ne_zero _).symm
      _ = (2 : ℂ)⁻¹ • ContinuousLinearMap.blockOp (1 + C) S S (1 - C) := by rw [hc]; simp
  have hD2_conj : U.symm.conjStarAlgEquiv ((N.proj + M.proj - 1) * (N.proj + M.proj - 1)) =
      ContinuousLinearMap.blockOp (C ^ 2) 0 0 (C ^ 2) := by
    have hD : U.symm.conjStarAlgEquiv (N.proj + M.proj - 1) =
        ContinuousLinearMap.blockOp C 0 0 (-C) := by
      rw [map_sub, map_one, hU_add, ← ContinuousLinearMap.blockOp_one,
        ← ContinuousLinearMap.blockOp_sub]; simp
    rw [map_mul, hD, ContinuousLinearMap.mul_def, ContinuousLinearMap.blockOp_comp_blockOp]
    simp [sq, ContinuousLinearMap.mul_def]
  have hPQP_form : N.proj * M.proj * N.proj =
      (N.proj + M.proj - 1) * (N.proj + M.proj - 1) * N.proj := by
    noncomm_ring; simp only [← mul_assoc, N.proj_idem, M.proj_idem]; abel
  refine ⟨U, W₀.trans U, hU_add, hU_sub, ?_⟩; ext p
  have hp : (W₀.symm.conjStarAlgEquiv (U.symm.conjStarAlgEquiv (N.proj * M.proj * N.proj))) p =
      ContinuousLinearMap.blockOp (C ^ 2) 0 0 0 p := by
    rw [hPQP_form, map_mul, map_mul, hD2_conj, hP_conj, hW₀_D, hW₀_P, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.blockOp_comp_blockOp]; simp [C]
  dsimp only [C] at hp; exact hp

end
end HalmosCosSin

/-! ### Part 1b: Davis Symmetry on `(N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ` -/

section DavisSymmetry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_symmetry_intertwining_proj_of_isInGenericPosition {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N M : ClosedSubmodule ℂ E} (hgen : IsInGenericPosition N M) :
    ∃ V : E →L[ℂ] E, IsSelfAdjoint V ∧ V * V = 1 ∧ V * N.proj * V = M.proj := by
  let H₀ := halmosSpace N M
  obtain ⟨U, _, hU_add, hU_sub, _⟩ := exists_unitary_halmosBlock_of_isInGenericPosition hgen
  let V₀ : WithLp 2 (H₀ × H₀) →L[ℂ] WithLp 2 (H₀ × H₀) := ContinuousLinearMap.blockOp 1 0 0 (-1)
  have hV₀_sa : IsSelfAdjoint V₀ := ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
    ⟨IsSelfAdjoint.one _, (IsSelfAdjoint.one _).neg, by simp⟩
  have hV₀_sq : V₀ * V₀ = 1 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.blockOp_comp_blockOp]
    simp [ContinuousLinearMap.one_def]
  let V : E →L[ℂ] E := (U : WithLp 2 (H₀ × H₀) →L[ℂ] E) ∘L V₀ ∘L (U.symm : E →L[ℂ] _)
  have hVsa : IsSelfAdjoint V := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
      LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm, hV₀_sa.adjoint_eq,
      ContinuousLinearMap.comp_assoc]
  have hV2 : V * V = 1 := by
    ext x; change U (V₀ (U.symm (U (V₀ (U.symm x))))) = x
    rw [U.symm_apply_apply, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      hV₀_sq, one_apply_eq_self, U.apply_symm_apply]
  have hV_conj : U.symm.conjStarAlgEquiv V = V₀ := by ext p; simp [V]
  have hV_add : V * (N.proj + M.proj) * V = N.proj + M.proj := by
    apply U.symm.conjStarAlgEquiv.injective
    change U.symm.conjStarAlgEquiv (V * (N.proj + M.proj) * V) =
      U.symm.conjStarAlgEquiv (N.proj + M.proj)
    rw [map_mul, map_mul, hV_conj, hU_add]; ext p; apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> simp [V₀]; abel
  have hV_sub : V * (N.proj - M.proj) * V = -(N.proj - M.proj) := by
    apply U.symm.conjStarAlgEquiv.injective
    change U.symm.conjStarAlgEquiv (V * (N.proj - M.proj) * V) =
      U.symm.conjStarAlgEquiv (-(N.proj - M.proj))
    rw [map_mul, map_mul, map_neg, hV_conj, hU_sub]; ext p; apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> simp [V₀]
  have hVP : V * N.proj * V = M.proj := by
    have h2 : (2 : ℂ) • (V * N.proj * V) = (2 : ℂ) • M.proj := by
      calc (2 : ℂ) • (V * N.proj * V) = V * ((N.proj + M.proj) + (N.proj - M.proj)) * V := by
            rw [two_smul]; noncomm_ring
        _ = V * (N.proj + M.proj) * V + V * (N.proj - M.proj) * V := by rw [mul_add, add_mul]
        _ = (N.proj + M.proj) - (N.proj - M.proj) := by rw [hV_add, hV_sub, ← sub_eq_add_neg]
        _ = (2 : ℂ) • M.proj := by rw [two_smul]; abel
    exact smul_right_injective (E →L[ℂ] E) two_ne_zero h2
  exact ⟨V, hVsa, hV2, hVP⟩

private lemma genericPart_le_orthogonal_offDiagonal (N M : ClosedSubmodule ℂ H) :
    genericPart N M ≤ (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ := by
  rw [genericPart_def, ClosedSubmodule.orthogonal_le_orthogonal_iff]
  exact sup_le (le_sup_right.trans le_sup_left) le_sup_right

private lemma mem_sup_inf_of_mem_orthogonal_offDiagonal (N M : ClosedSubmodule ℂ H) {y : H}
    (hyK : y ∈ (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ) (hyG : y ∈ (genericPart N M)ᗮ) :
    y ∈ N ⊓ M ⊔ Nᗮ ⊓ Mᗮ := by
  set L : ClosedSubmodule ℂ H := N ⊓ M ⊔ Nᗮ ⊓ Mᗮ
  set R : ClosedSubmodule ℂ H := (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M) ⊔ genericPart N M
  have hfive := pairwise_isOrtho_fivePartFamily N M
  have hLR : L.toSubmodule.IsOrtho R.toSubmodule := by
    rw [Submodule.isOrtho_iff_le]; change L ≤ Rᗮ
    refine sup_le (ClosedSubmodule.orthogonal_le_orthogonal_iff.mp ?_)
      (ClosedSubmodule.orthogonal_le_orthogonal_iff.mp ?_)
    · rw [ClosedSubmodule.orthogonal_orthogonal_eq]
      exact sup_le (sup_le (Submodule.isOrtho_iff_le.mp (hfive (by decide : (0 : Fin 5) ≠ 2)).symm)
        (Submodule.isOrtho_iff_le.mp (hfive (by decide : (0 : Fin 5) ≠ 3)).symm))
        (Submodule.isOrtho_iff_le.mp (hfive (by decide : (0 : Fin 5) ≠ 4)).symm)
    · rw [ClosedSubmodule.orthogonal_orthogonal_eq]
      exact sup_le (sup_le (Submodule.isOrtho_iff_le.mp (hfive (by decide : (1 : Fin 5) ≠ 2)).symm)
        (Submodule.isOrtho_iff_le.mp (hfive (by decide : (1 : Fin 5) ≠ 3)).symm))
        (Submodule.isOrtho_iff_le.mp (hfive (by decide : (1 : Fin 5) ≠ 4)).symm)
  have hsplit : L ⊔ R = ⊤ := by
    rw [eq_top_iff, ← iSup_fivePartFamily N M, iSup_le_iff]; intro i; fin_cases i
    · exact le_sup_left.trans' le_sup_left
    · exact le_sup_left.trans' le_sup_right
    · exact le_sup_right.trans' (le_sup_left.trans' le_sup_left)
    · exact le_sup_right.trans' (le_sup_left.trans' le_sup_right)
    · exact le_sup_right.trans' le_sup_right
  have hz : y - (L.proj y + R.proj y) = 0 := by
    set z := y - (L.proj y + R.proj y)
    have hzL : z ∈ Lᗮ := by
      rw [ClosedSubmodule.mem_orthogonal]; intro a ha
      have h1 : ⟪a, y - L.proj y⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]; exact L.toSubmodule.starProjection_inner_eq_zero y a ha
      rw [show z = (y - L.proj y) - R.proj y by dsimp only [z]; abel, inner_sub_right, h1,
        hLR.inner_eq ha (R.proj_apply_mem y), sub_zero]
    have hzR : z ∈ Rᗮ := by
      rw [ClosedSubmodule.mem_orthogonal]; intro b hb
      have h1 : ⟪b, y - R.proj y⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]; exact R.toSubmodule.starProjection_inner_eq_zero y b hb
      rw [show z = (y - R.proj y) - L.proj y by dsimp only [z]; abel, inner_sub_right, h1,
        hLR.symm.inner_eq hb (L.proj_apply_mem y), sub_zero]
    exact inner_self_eq_zero.mp ((ClosedSubmodule.mem_orthogonal _ _).mp
      (show z ∈ (L ⊔ R)ᗮ by rw [← ClosedSubmodule.inf_orthogonal]; exact ⟨hzL, hzR⟩) z
      (hsplit ▸ ClosedSubmodule.mem_top))
  have hR0 : R.proj y = 0 := by
    rw [ClosedSubmodule.proj_apply_eq_zero_iff, ← ClosedSubmodule.inf_orthogonal]; exact ⟨hyK, hyG⟩
  rw [hR0, add_zero, sub_eq_zero] at hz; rw [hz]; exact L.proj_apply_mem y

private lemma exists_symmetry_on_subspace_split {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P' Q' : K →L[ℂ] K}
    (G : Submodule ℂ K) [CompleteSpace G] (hGP : ∀ x ∈ G, P' x ∈ G) (hGQ : ∀ x ∈ G, Q' x ∈ G)
    (hPsa : IsSelfAdjoint P') (hQsa : IsSelfAdjoint Q') (hPQ_orth : ∀ y ∈ Gᗮ, P' y = Q' y)
    (hVG : ∃ VG : G →L[ℂ] G, IsSelfAdjoint VG ∧ VG * VG = 1 ∧
      VG * P'.restrict hGP * VG = Q'.restrict hGQ) :
    ∃ V : K →L[ℂ] K, IsSelfAdjoint V ∧ V * V = 1 ∧ V * P' * V = Q' ∧
      V * (P' - Q') * V = -(P' - Q') ∧
      ∀ μ : ℂ, μ ∈ spectrum ℂ (P' - Q') ↔ -μ ∈ spectrum ℂ (P' - Q') := by
  obtain ⟨VG, hVG_sa, hVG_sq, hVG_PQ⟩ := hVG
  have hG_red_P := (hPsa.isSymmetric.isReducing_iff_mem_invtSubmodule G).mpr hGP
  have hG_red_Q := (hQsa.isSymmetric.isReducing_iff_mem_invtSubmodule G).mpr hGQ
  let decomp : K ≃ₗᵢ[ℂ] WithLp 2 (↥G × ↥Gᗮ) := G.orthogonalDecomposition
  let decompL : K →L[ℂ] WithLp 2 (↥G × ↥Gᗮ) := (decomp : K →L[ℂ] _)
  let decompSymmL : WithLp 2 (↥G × ↥Gᗮ) →L[ℂ] K := (decomp.symm : _ →L[ℂ] K)
  let V : K →L[ℂ] K := decompSymmL ∘L ContinuousLinearMap.blockOp VG 0 0 1 ∘L decompL
  have hVsa : IsSelfAdjoint V := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
      LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm,
      (ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
        ⟨hVG_sa, IsSelfAdjoint.one _, by simp⟩).adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hV2 : V * V = 1 := by
    ext x; change decomp.symm (ContinuousLinearMap.blockOp VG 0 0 1
      (decomp (decomp.symm (ContinuousLinearMap.blockOp VG 0 0 1 (decomp x))))) = x
    rw [decomp.apply_symm_apply, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ContinuousLinearMap.blockOp_mul_blockOp]
    simp [← ContinuousLinearMap.mul_def, hVG_sq, ContinuousLinearMap.blockOp_one]
  have hP'_block := ContinuousLinearMap.conj_orthogonalDecomposition_of_isReducing P' G hG_red_P
  have hQ'_block := ContinuousLinearMap.conj_orthogonalDecomposition_of_isReducing Q' G hG_red_Q
  let hG_orth_P := P'.restrict (fun x hx ↦
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      hG_red_P.orthogonal_mem_invtSubmodule x hx)
  have hG_orth_PQ : hG_orth_P = Q'.restrict (fun x hx ↦
      (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        hG_red_Q.orthogonal_mem_invtSubmodule x hx) := by
    ext y : 1; apply Subtype.ext; exact hPQ_orth y.1 y.2
  have hVP : V * P' * V = Q' := by
    have hV_conj : decompL ∘L V ∘L decompSymmL = ContinuousLinearMap.blockOp VG 0 0 1 := by
      ext p; simp [V, decompL, decompSymmL]
    have hconj : decompL ∘L (V * P' * V) ∘L decompSymmL = decompL ∘L Q' ∘L decompSymmL := by
      calc decompL ∘L (V * P' * V) ∘L decompSymmL
          = (decompL ∘L V ∘L decompSymmL) * (decompL ∘L P' ∘L decompSymmL) *
              (decompL ∘L V ∘L decompSymmL) := by
            ext p; simp [ContinuousLinearMap.mul_def, decompL, decompSymmL]
        _ = ContinuousLinearMap.blockOp VG 0 0 1 *
              ContinuousLinearMap.blockOp (P'.restrict hGP) 0 0 hG_orth_P *
              ContinuousLinearMap.blockOp VG 0 0 1 := by rw [hV_conj, hP'_block]
        _ = ContinuousLinearMap.blockOp (VG * P'.restrict hGP * VG) 0 0 hG_orth_P := by
            simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.blockOp_comp_blockOp,
              ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
              ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
        _ = ContinuousLinearMap.blockOp (Q'.restrict hGQ) 0 0 _ := by rw [hVG_PQ, hG_orth_PQ]
        _ = decompL ∘L Q' ∘L decompSymmL := hQ'_block.symm
    ext x; simpa [decompL, decompSymmL] using congrArg
      (fun f : WithLp 2 _ →L[ℂ] WithLp 2 _ ↦ decomp.symm (f (decomp x))) hconj
  have hVQ : V * Q' * V = P' := by
    calc V * Q' * V = V * (V * P' * V) * V := by rw [hVP]
      _ = (V * V) * P' * (V * V) := by simp only [mul_assoc]
      _ = P' := by rw [hV2, one_mul, mul_one]
  have hV_sub : V * (P' - Q') * V = -(P' - Q') := by rw [mul_sub, sub_mul, hVP, hVQ, neg_sub]
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (P' - Q') ↔ -μ ∈ spectrum ℂ (P' - Q') := fun μ ↦ by
    let V_iso := symmetryToEquiv V hVsa hV2
    have hsp : spectrum ℂ (-(P' - Q')) = spectrum ℂ (P' - Q') := by
      rw [← show V_iso.conjStarAlgEquiv (P' - Q') = -(P' - Q') from
        ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hV_sub x]
      exact AlgEquiv.spectrum_eq V_iso.conjStarAlgEquiv.toAlgEquiv (P' - Q')
    nth_rw 2 [← hsp]; rw [spectrum.mem_iff, spectrum.mem_iff,
      show algebraMap ℂ (K →L[ℂ] K) (-μ) - -(P' - Q') =
          -(algebraMap ℂ (K →L[ℂ] K) μ - (P' - Q')) by rw [map_neg, sub_neg_eq_add]; abel,
      IsUnit.neg_iff]
  exact ⟨V, hVsa, hV2, hVP, hV_sub, hspec⟩

public section

/-- The subspace `(N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ` is invariant under `N.proj`. -/
theorem orthogonal_offDiagonal_invariant_proj_left (N M : ClosedSubmodule ℂ H) :
    ∀ x ∈ (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ, N.proj x ∈ (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ := fun x hx ↦ by
  rw [← ClosedSubmodule.inf_orthogonal, ClosedSubmodule.mem_inf,
    ClosedSubmodule.mem_orthogonal, ClosedSubmodule.mem_orthogonal] at hx ⊢
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← N.inner_proj_left_eq_right, (N.proj_apply_eq_self_iff).mpr hy.1]; exact hx.1 y hy
  · rw [← N.inner_proj_left_eq_right, (N.proj_apply_eq_zero_iff).mpr hy.1, inner_zero_left]

/-- The subspace `(N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ` is invariant under `M.proj`. -/
theorem orthogonal_offDiagonal_invariant_proj_right (N M : ClosedSubmodule ℂ H) :
    ∀ x ∈ (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ, M.proj x ∈ (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ := fun x hx ↦ by
  rw [← ClosedSubmodule.inf_orthogonal, ClosedSubmodule.mem_inf,
    ClosedSubmodule.mem_orthogonal, ClosedSubmodule.mem_orthogonal] at hx ⊢
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← M.inner_proj_left_eq_right, (M.proj_apply_eq_zero_iff).mpr hy.2, inner_zero_left]
  · rw [← M.inner_proj_left_eq_right, (M.proj_apply_eq_self_iff).mpr hy.2]; exact hx.2 y hy

/-- **Davis's Symmetry on `(N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ`.** On `K = (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ`, there exists a
self-adjoint involution `V` intertwining the reductions `P'` and `Q'` of `N.proj` and `M.proj`,
so `V * (P' - Q') * V = -(P' - Q')` and `spectrum ℂ (P' - Q')` is symmetric about `0`. -/
theorem exists_symmetry_intertwining_proj_on_orthogonal_offDiagonal
    (N M : ClosedSubmodule ℂ H) :
    let K : ClosedSubmodule ℂ H := (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ
    let P' : K →L[ℂ] K := N.proj.restrict (orthogonal_offDiagonal_invariant_proj_left N M)
    let Q' : K →L[ℂ] K := M.proj.restrict (orthogonal_offDiagonal_invariant_proj_right N M)
    ∃ V : K →L[ℂ] K, IsSelfAdjoint V ∧ V * V = 1 ∧ V * P' * V = Q' ∧
      V * (P' - Q') * V = -(P' - Q') ∧
      ∀ μ : ℂ, μ ∈ spectrum ℂ (P' - Q') ↔ -μ ∈ spectrum ℂ (P' - Q') := by
  let hKN := orthogonal_offDiagonal_invariant_proj_left N M
  let hKM := orthogonal_offDiagonal_invariant_proj_right N M
  let K : ClosedSubmodule ℂ H := (N ⊓ Mᗮ ⊔ Nᗮ ⊓ M)ᗮ
  let P' : K →L[ℂ] K := N.proj.restrict hKN; let Q' : K →L[ℂ] K := M.proj.restrict hKM
  let G : ClosedSubmodule ℂ K := restrictSubspace K (genericPart N M)
  have hG_le : genericPart N M ≤ K := genericPart_le_orthogonal_offDiagonal N M
  have hGN : ∀ x ∈ G, P' x ∈ G := fun x hx ↦ genericPart_invariant_proj_left N M x.1 hx
  have hGM : ∀ x ∈ G, Q' x ∈ G := fun x hx ↦ genericPart_invariant_proj_right N M x.1 hx
  have hPQ_on_orth : ∀ y ∈ Gᗮ, P' y = Q' y := fun y hy ↦ by
    apply Subtype.ext; change N.proj y.1 = M.proj y.1
    have hyG : y.1 ∈ (genericPart N M)ᗮ := by
      rw [ClosedSubmodule.mem_orthogonal]; intro z hz
      exact (G.mem_orthogonal y).mp hy ⟨z, hG_le hz⟩ hz
    have hL := mem_sup_inf_of_mem_orthogonal_offDiagonal N M y.2 hyG
    have hker : N ⊓ M ⊔ Nᗮ ⊓ Mᗮ ≤ ⟨(N.proj - M.proj).ker, ContinuousLinearMap.isClosed_ker _⟩ := by
      refine sup_le (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · change N.proj z - M.proj z = 0
        rw [(N.proj_apply_eq_self_iff).mpr hz.1, (M.proj_apply_eq_self_iff).mpr hz.2, sub_self]
      · change N.proj z - M.proj z = 0
        rw [(N.proj_apply_eq_zero_iff).mpr hz.1, (M.proj_apply_eq_zero_iff).mpr hz.2, sub_zero]
    exact sub_eq_zero.mp (show (N.proj - M.proj) y.1 = 0 from hker hL)
  have hG_gen : IsInGenericPosition (restrictSubspace G (restrictSubspace K N))
      (restrictSubspace G (restrictSubspace K M)) := by
    let eG : G ≃ₗᵢ[ℂ] genericPart N M :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hG_le x.2⟩, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    have hmapN : (restrictSubspace G (restrictSubspace K N)).mapEquiv eG.toContinuousLinearEquiv =
        restrictSubspace (genericPart N M) N := by
      rw [SetLike.ext_iff]; intro x; rw [ClosedSubmodule.mem_mapEquiv_iff]; rfl
    have hmapM : (restrictSubspace G (restrictSubspace K M)).mapEquiv eG.toContinuousLinearEquiv =
        restrictSubspace (genericPart N M) M := by
      rw [SetLike.ext_iff]; intro x; rw [ClosedSubmodule.mem_mapEquiv_iff]; rfl
    rw [← isInGenericPosition_mapEquiv_iff eG, hmapN, hmapM]
    exact isInGenericPosition_genericPart N M
  obtain ⟨VG, hVG_sa, hVG_sq, hVG_PQ⟩ :=
    exists_symmetry_intertwining_proj_of_isInGenericPosition hG_gen
  have hPKN := restrictSubspace_proj_eq K N hKN; have hPKM := restrictSubspace_proj_eq K M hKM
  have hP'G : P'.restrict hGN = (restrictSubspace G (restrictSubspace K N)).proj := by
    rw [restrictSubspace_proj_eq G (restrictSubspace K N) (by rw [hPKN]; exact hGN)]
    ext x : 1; apply Subtype.ext; exact (DFunLike.congr_fun hPKN x.1).symm
  have hQ'G : Q'.restrict hGM = (restrictSubspace G (restrictSubspace K M)).proj := by
    rw [restrictSubspace_proj_eq G (restrictSubspace K M) (by rw [hPKM]; exact hGM)]
    ext x : 1; apply Subtype.ext; exact (DFunLike.congr_fun hPKM x.1).symm
  exact @exists_symmetry_on_subspace_split K _ _ _ P' Q' G.toSubmodule G.isClosed.completeSpace_coe
    hGN hGM (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
      N.proj_selfAdjoint.isSymmetric x.1 y.1)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
      M.proj_selfAdjoint.isSymmetric x.1 y.1)
    hPQ_on_orth ⟨VG, hVG_sa, hVG_sq, by rw [hP'G, hQ'G]; exact hVG_PQ⟩

end
end DavisSymmetry

/-! ### Part 3: Halmos Spectral Correspondences -/

section SpectralCorrespondences
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma spectrum_blockOp_diag {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (A : E₁ →L[ℂ] E₁) (D : E₂ →L[ℂ] E₂) :
    spectrum ℂ (ContinuousLinearMap.blockOp A 0 0 D) = spectrum ℂ A ∪ spectrum ℂ D := by
  ext μ; rw [Set.mem_union, spectrum.mem_iff, spectrum.mem_iff, spectrum.mem_iff]
  have hsub : algebraMap ℂ (WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) μ -
      ContinuousLinearMap.blockOp A 0 0 D =
      ContinuousLinearMap.blockOp (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - A) 0 0
        (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - D) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← ContinuousLinearMap.blockOp_one,
      ← ContinuousLinearMap.blockOp_smul, ← ContinuousLinearMap.blockOp_sub]
    simp only [smul_zero, sub_zero]
  rw [hsub, ContinuousLinearMap.isUnit_blockOp_diag_iff, not_and_or]

public section

theorem spectrum_proj_add_proj_eq {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) :
    spectrum ℂ (N.proj + M.proj) =
      (fun t : ℂ ↦ 1 + t) '' spectrum ℂ (halmosCos N M) ∪
      (fun t : ℂ ↦ 1 - t) '' spectrum ℂ (halmosCos N M) := by
  obtain ⟨U, _, hU_add, _, _⟩ := exists_unitary_halmosBlock_of_isInGenericPosition hgen
  rw [← show spectrum ℂ (U.symm.conjStarAlgEquiv (N.proj + M.proj)) = spectrum ℂ (N.proj + M.proj)
      from AlgEquiv.spectrum_eq U.symm.conjStarAlgEquiv.toAlgEquiv (N.proj + M.proj),
    hU_add, spectrum_blockOp_diag]
  congr 1 <;> ext μ <;> rw [Set.mem_image, spectrum.mem_iff]
  · refine ⟨fun h ↦ ⟨μ - 1, ?_, by ring⟩, fun ⟨t, ht, hEq⟩ ↦ ?_⟩
    · rw [spectrum.mem_iff, map_sub, map_one]; convert h using 2; abel
    · rw [← hEq]; rw [spectrum.mem_iff] at ht; convert ht using 2; rw [map_add, map_one]; abel
  · refine ⟨fun h ↦ ⟨1 - μ, ?_, by ring⟩, fun ⟨t, ht, hEq⟩ ↦ ?_⟩
    · rw [spectrum.mem_iff, ← IsUnit.neg_iff, map_sub, map_one]; convert h using 2; abel
    · rw [← hEq, ← IsUnit.neg_iff]; rw [spectrum.mem_iff] at ht
      convert ht using 2; rw [map_sub, map_one]; abel

theorem spectrum_proj_sub_proj_eq {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) :
    spectrum ℂ (N.proj - M.proj) =
      spectrum ℂ (halmosSin N M) ∪ Neg.neg '' spectrum ℂ (halmosSin N M) := by
  let H₀ := halmosSpace N M; let S := halmosSin N M
  obtain ⟨U, _, _, hU_sub, _⟩ := exists_unitary_halmosBlock_of_isInGenericPosition hgen
  let a : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have ha2 : a * a = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 2⁻¹ := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; linarith [sq (Real.sqrt 2)]
    dsimp only [a]; rw [← Complex.ofReal_mul, hr]; norm_num
  have h2a : (2 : ℂ) * (a * a) = 1 := by rw [ha2]; norm_num
  have ha_sa : IsSelfAdjoint (a • (1 : H₀ →L[ℂ] H₀)) :=
    (show IsSelfAdjoint a by
      dsimp only [a]; rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]).smul (.one _)
  have ha_neg : IsSelfAdjoint (-(a • (1 : H₀ →L[ℂ] H₀))) := ha_sa.neg
  have hsum : (a • (1 : H₀ →L[ℂ] H₀)) * (a • 1) + (-(a • 1)) * (-(a • 1)) = 1 := by
    rw [neg_mul_neg]; ext x : 1; change a • (a • x) + a • (a • x) = x
    rw [smul_smul, ← two_smul ℂ, smul_smul, h2a, one_smul]
  let Wsym := blockOpRotation ha_sa ha_neg (Commute.neg_right (.refl _)) hsum
  have hconj : Wsym.conjStarAlgEquiv (ContinuousLinearMap.blockOp 0 S S 0) =
      ContinuousLinearMap.blockOp S 0 0 (-S) := by
    rw [blockOpRotation_conj]; ext p
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_blockOp,
      ha_sa.adjoint_eq, map_neg, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, zero_apply, add_zero, zero_add, smul_apply, one_apply_eq_self, neg_apply,
      neg_neg]
    have hp1 (x : H₀) : a • S (a • x) + a • S (a • x) = S x := by
      rw [map_smul, smul_smul, ← two_smul ℂ, smul_smul, h2a, one_smul]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · rw [map_add, map_add, map_neg, smul_add, smul_add, smul_neg, add_add_add_comm, hp1,
        add_neg_cancel, add_zero]
    · calc -(a • S (a • p.fst + a • p.snd)) + a • S (a • p.fst + -(a • p.snd))
          = (-(a • S (a • p.fst)) + a • S (a • p.fst)) +
              -(a • S (a • p.snd) + a • S (a • p.snd)) := by
            rw [map_add, map_add, map_neg, smul_add, smul_add, smul_neg, neg_add]; abel
        _ = -S p.snd := by rw [neg_add_cancel, zero_add, hp1]
  rw [← show spectrum ℂ (U.symm.conjStarAlgEquiv (N.proj - M.proj)) = spectrum ℂ (N.proj - M.proj)
      from AlgEquiv.spectrum_eq U.symm.conjStarAlgEquiv.toAlgEquiv (N.proj - M.proj), hU_sub,
    ← show spectrum ℂ (Wsym.conjStarAlgEquiv (ContinuousLinearMap.blockOp 0 S S 0)) =
      spectrum ℂ (ContinuousLinearMap.blockOp 0 S S 0) from
      AlgEquiv.spectrum_eq Wsym.conjStarAlgEquiv.toAlgEquiv (ContinuousLinearMap.blockOp 0 S S 0),
    hconj, spectrum_blockOp_diag]
  congr 1; ext μ; rw [Set.mem_image, spectrum.mem_iff]
  refine ⟨fun h ↦ ⟨-μ, ?_, neg_neg μ⟩, fun ⟨t, ht, hEq⟩ ↦ ?_⟩
  · rw [spectrum.mem_iff, ← IsUnit.neg_iff, map_neg]; convert h using 2; abel
  · rw [← hEq, ← IsUnit.neg_iff]; rw [spectrum.mem_iff] at ht
    convert ht using 2; rw [map_neg]; abel

theorem spectrum_proj_mul_proj_mul_proj_sdiff_zero {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    spectrum ℂ (N.proj * M.proj * N.proj) \ {0} = spectrum ℂ (halmosCos N M ^ 2) \ {0} := by
  obtain ⟨_, W, _, _, hW_pqp⟩ := exists_unitary_halmosBlock_of_isInGenericPosition hgen
  rw [← show spectrum ℂ (W.symm.conjStarAlgEquiv (N.proj * M.proj * N.proj)) =
      spectrum ℂ (N.proj * M.proj * N.proj) from
      AlgEquiv.spectrum_eq W.symm.conjStarAlgEquiv.toAlgEquiv (N.proj * M.proj * N.proj),
    hW_pqp, spectrum_blockOp_diag]
  have h0_sub : spectrum ℂ (0 : halmosSpace N M →L[ℂ] halmosSpace N M) ⊆ {0} := fun μ hμ ↦ by
    by_contra hne; rw [spectrum.mem_iff, sub_zero] at hμ
    exact hμ (IsUnit.map (algebraMap ℂ _) (Ne.isUnit hne))
  ext μ; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ ⟨h.elim id fun h2 ↦ absurd (h0_sub h2) hne, hne⟩,
    fun ⟨h, hne⟩ ↦ ⟨Or.inl h, hne⟩⟩

end

private lemma nontrivial_halmosSpace_of_nontrivial [Nontrivial H]
    {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) :
    Nontrivial (halmosSpace N M) := by
  obtain ⟨_, W, _, _, _⟩ := exists_unitary_halmosBlock_of_isInGenericPosition hgen
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have hprod : Subsingleton (WithLp 2 (halmosSpace N M × halmosSpace N M)) :=
    ⟨fun _ _ ↦ WithLp.ofLp_injective 2 (Subsingleton.elim _ _)⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  exact hxy (by simpa using congrArg W (Subsingleton.elim (W.symm x) (W.symm y)))

public section

theorem zero_mem_spectrum_proj_mul_proj_mul_proj_of_nontrivial [Nontrivial H]
    {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) :
    (0 : ℂ) ∈ spectrum ℂ (N.proj * M.proj * N.proj) := by
  obtain ⟨_, W, _, _, hW_pqp⟩ := exists_unitary_halmosBlock_of_isInGenericPosition hgen
  rw [← show spectrum ℂ (W.symm.conjStarAlgEquiv (N.proj * M.proj * N.proj)) =
      spectrum ℂ (N.proj * M.proj * N.proj) from
      AlgEquiv.spectrum_eq W.symm.conjStarAlgEquiv.toAlgEquiv (N.proj * M.proj * N.proj),
    hW_pqp, spectrum_blockOp_diag]
  exact Or.inr <| by
    have hH₀ := nontrivial_halmosSpace_of_nontrivial hgen
    rw [spectrum.mem_iff, map_zero, sub_zero]; exact not_isUnit_zero

end

private lemma spectrum_nonneg_le_one_subset {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {A : E₀ →L[ℂ] E₀} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    spectrum ℝ A ⊆ Set.Icc 0 1 :=
  (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA0).isSelfAdjoint 0 1).mp
    ⟨by simpa using hA0, by simpa using hA1⟩

public section

theorem spectrum_halmosSinSq_eq_one_sub_spectrum_halmosCosSq {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    spectrum ℝ (halmosSin N M ^ 2) = (fun μ : ℝ ↦ 1 - μ) '' spectrum ℝ (halmosCos N M ^ 2) ∧
      spectrum ℝ (halmosSin N M ^ 2) ⊆ Set.Icc 0 1 ∧
      IsCompact (spectrum ℝ (halmosSin N M ^ 2)) ∧
      (Nontrivial H → (spectrum ℝ (halmosSin N M ^ 2)).Nonempty) := by
  have hSsa := isSelfAdjoint_halmosSin N M; have hCsa := isSelfAdjoint_halmosCos N M
  have hC2_sa := hCsa.pow 2; have hS2_sa := hSsa.pow 2
  have hS2_eq : halmosSin N M ^ 2 = 1 - halmosCos N M ^ 2 :=
    eq_sub_of_add_eq' (halmosCos_sq_add_halmosSin_sq N M)
  have hcfc : (1 - halmosCos N M ^ 2) = cfc (fun μ : ℝ ↦ 1 - μ) (halmosCos N M ^ 2) := by
    have hid : halmosCos N M ^ 2 = cfc (fun μ : ℝ ↦ μ) (halmosCos N M ^ 2) := (cfc_id' ℝ _).symm
    rw [cfc_sub (fun _ ↦ 1) (fun μ : ℝ ↦ μ) (halmosCos N M ^ 2), cfc_const 1 _ hC2_sa, map_one,
      ← hid]
  have hsq0 {A : halmosSpace N M →L[ℂ] halmosSpace N M} (hA : IsSelfAdjoint A) : 0 ≤ A ^ 2 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr <| by
      rw [sq, ContinuousLinearMap.mul_def]; nth_rw 1 [← hA.adjoint_eq]
      exact ContinuousLinearMap.isPositive_adjoint_comp_self _
  refine ⟨by rw [hS2_eq, hcfc, cfc_map_spectrum (fun μ : ℝ ↦ 1 - μ) (halmosCos N M ^ 2) hC2_sa],
    spectrum_nonneg_le_one_subset (hsq0 hSsa) (by rw [hS2_eq, sub_le_self_iff]; exact hsq0 hCsa),
    ContinuousFunctionalCalculus.isCompact_spectrum _, fun _ ↦ ?_⟩
  have hH₀ := nontrivial_halmosSpace_of_nontrivial hgen
  have hEnd_nt : Nontrivial (halmosSpace N M →L[ℂ] halmosSpace N M) := ⟨⟨1, 0, fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : halmosSpace N M)
    exact hv (by simpa using DFunLike.congr_fun h v)⟩⟩
  exact ContinuousFunctionalCalculus.spectrum_nonempty (halmosSin N M ^ 2) hS2_sa

end

private lemma mem_spectrum_sq_iff_of_nonneg {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {A : E₀ →L[ℂ] E₀} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    {r : ℝ} : r ∈ spectrum ℝ (A ^ 2) ↔ 0 ≤ r ∧ r ≤ 1 ∧ Real.sqrt r ∈ spectrum ℝ A := by
  have hAsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA0).isSelfAdjoint
  rw [show spectrum ℝ (A ^ 2) = (fun t : ℝ ↦ t ^ 2) '' spectrum ℝ A by
    rw [← cfc_pow_id (R := ℝ) A 2 hAsa, cfc_map_spectrum (fun t : ℝ ↦ t ^ 2) A hAsa], Set.mem_image]
  refine ⟨fun ⟨t, ht, heq⟩ ↦ ?_, fun ⟨hr0, _, hsqrt⟩ ↦ ⟨Real.sqrt r, hsqrt, Real.sq_sqrt hr0⟩⟩
  subst heq; have ht_icc := spectrum_nonneg_le_one_subset hA0 hA1 ht
  exact ⟨sq_nonneg t, by nlinarith [ht_icc.1, ht_icc.2], by rwa [Real.sqrt_sq ht_icc.1]⟩

private lemma mem_spectrum_pqp_iff_halmosCosSq {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam : ℂ) ∈ spectrum ℂ (N.proj * M.proj * N.proj) ↔ lam ∈ spectrum ℝ (halmosCos N M ^ 2) := by
  have h := congrArg (fun S : Set ℂ ↦ (lam : ℂ) ∈ S)
    (spectrum_proj_mul_proj_mul_proj_sdiff_zero hgen)
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Complex.ofReal_ne_zero.mpr hlam,
    not_false_eq_true, and_true] at h
  rw [h, ((isSelfAdjoint_halmosCos N M).pow 2).coe_mem_spectrum_complex]

public section

/-- **Halmos Spectral Relation (Difference).** For `IsInGenericPosition N M` and `lam : ℝ` with
`lam ≠ 0`, `(lam : ℂ) ∈ spectrum ℂ (N.proj * M.proj * N.proj)` iff `lam ≤ 1` and both
`±Real.sqrt (1 - lam)` belong to `spectrum ℂ (N.proj - M.proj)`. -/
theorem mem_spectrum_proj_mul_proj_mul_proj_iff_mem_spectrum_proj_sub_proj
    {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam : ℂ) ∈ spectrum ℂ (N.proj * M.proj * N.proj) ↔
      lam ≤ 1 ∧ (Real.sqrt (1 - lam) : ℂ) ∈ spectrum ℂ (N.proj - M.proj) ∧
        (-(Real.sqrt (1 - lam) : ℂ)) ∈ spectrum ℂ (N.proj - M.proj) := by
  have hSsa := isSelfAdjoint_halmosSin N M
  have hS_sub := spectrum_nonneg_le_one_subset (halmosSin_nonneg N M) (halmosSin_le_one N M)
  have h1lam : 1 - lam ∈ spectrum ℝ (halmosSin N M ^ 2) ↔ lam ∈ spectrum ℝ (halmosCos N M ^ 2) := by
    rw [(spectrum_halmosSinSq_eq_one_sub_spectrum_halmosCosSq hgen).1, Set.mem_image]
    exact ⟨fun ⟨μ, hμ, heq⟩ ↦ by rwa [show μ = lam by linarith] at hμ, fun h ↦ ⟨lam, h, rfl⟩⟩
  rw [mem_spectrum_pqp_iff_halmosCosSq hgen hlam, ← h1lam,
    mem_spectrum_sq_iff_of_nonneg (halmosSin_nonneg N M) (halmosSin_le_one N M),
    spectrum_proj_sub_proj_eq hgen]
  have hsqrt_pos_mem : (Real.sqrt (1 - lam) : ℂ) ∈
      spectrum ℂ (halmosSin N M) ∪ Neg.neg '' spectrum ℂ (halmosSin N M) ↔
      Real.sqrt (1 - lam) ∈ spectrum ℝ (halmosSin N M) := by
    rw [Set.mem_union, Set.mem_image, hSsa.coe_mem_spectrum_complex]
    refine ⟨fun h ↦ h.elim id ?_, fun h ↦ Or.inl h⟩; rintro ⟨t, ht, hneg⟩
    obtain ⟨r, hr, rfl⟩ := (hSsa.spectrumRestricts.algebraMap_image ▸ ht :
      t ∈ Complex.ofReal '' spectrum ℝ (halmosSin N M))
    have hr_eq : -r = Real.sqrt (1 - lam) := Complex.ofReal_injective (by simpa using hneg)
    have hsq0 : Real.sqrt (1 - lam) = 0 := by
      linarith [(hS_sub hr).1, Real.sqrt_nonneg (1 - lam)]
    simpa [hsq0, show r = 0 by linarith] using hr
  refine ⟨fun ⟨h1l, _, hsqrt⟩ ↦ ⟨by linarith, hsqrt_pos_mem.mpr hsqrt,
    Or.inr ⟨(Real.sqrt (1 - lam) : ℂ), hSsa.coe_mem_spectrum_complex.mpr hsqrt, rfl⟩⟩,
    fun ⟨hl1, hmem, _⟩ ↦ ?_⟩
  have h1l : 0 ≤ 1 - lam := sub_nonneg.mpr hl1
  have hsqrt := hsqrt_pos_mem.mp hmem
  exact ⟨h1l, by have := (hS_sub hsqrt).2
                 nlinarith [Real.sqrt_nonneg (1 - lam), Real.sq_sqrt h1l], hsqrt⟩

/-- **Halmos Spectral Relation (Sum).** For `IsInGenericPosition N M` and `lam : ℝ` with `lam ≠ 0`,
`(lam : ℂ) ∈ spectrum ℂ (N.proj * M.proj * N.proj)` iff `0 ≤ lam` and both
`1 ± Real.sqrt lam` belong to `spectrum ℂ (N.proj + M.proj)`. -/
theorem mem_spectrum_proj_mul_proj_mul_proj_iff_mem_spectrum_proj_add_proj
    {N M : ClosedSubmodule ℂ H} (hgen : IsInGenericPosition N M) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam : ℂ) ∈ spectrum ℂ (N.proj * M.proj * N.proj) ↔
      0 ≤ lam ∧ ((1 + Real.sqrt lam : ℝ) : ℂ) ∈ spectrum ℂ (N.proj + M.proj) ∧
        ((1 - Real.sqrt lam : ℝ) : ℂ) ∈ spectrum ℂ (N.proj + M.proj) := by
  have hCsa := isSelfAdjoint_halmosCos N M
  have hC_sub := spectrum_nonneg_le_one_subset (halmosCos_nonneg N M) (halmosCos_le_one N M)
  rw [mem_spectrum_pqp_iff_halmosCosSq hgen hlam,
    mem_spectrum_sq_iff_of_nonneg (halmosCos_nonneg N M) (halmosCos_le_one N M),
    spectrum_proj_add_proj_eq hgen]
  refine ⟨fun ⟨hl0, _, hsqrt⟩ ↦ ?_, fun ⟨hl0, hmem, _⟩ ↦ ?_⟩
  · have hmemC := hCsa.coe_mem_spectrum_complex.mpr hsqrt
    exact ⟨hl0, Or.inl ⟨_, hmemC, by push_cast; ring⟩, Or.inr ⟨_, hmemC, by push_cast; ring⟩⟩
  · have hsqrt_mem : Real.sqrt lam ∈ spectrum ℝ (halmosCos N M) := by
      rcases hmem with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · obtain ⟨r, _, rfl⟩ := (hCsa.spectrumRestricts.algebraMap_image ▸ ht :
          t ∈ Complex.ofReal '' spectrum ℝ (halmosCos N M))
        have hr_eq : 1 + r = 1 + Real.sqrt lam := Complex.ofReal_injective
          (by simpa [← Complex.ofReal_one, ← Complex.ofReal_add] using heq)
        rwa [show Real.sqrt lam = r by linarith]
      · obtain ⟨r, hr, rfl⟩ := (hCsa.spectrumRestricts.algebraMap_image ▸ ht :
          t ∈ Complex.ofReal '' spectrum ℝ (halmosCos N M))
        have hr_eq : 1 - r = 1 + Real.sqrt lam := Complex.ofReal_injective
          (by simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add] using heq)
        linarith [(hC_sub hr).1, Real.sqrt_pos.mpr (lt_of_le_of_ne hl0 hlam.symm)]
    exact ⟨hl0, by have := (hC_sub hsqrt_mem).2
                   nlinarith [Real.sqrt_nonneg lam, Real.sq_sqrt hl0], hsqrt_mem⟩

end
end SpectralCorrespondences

end PaperLib.ClosedSubmodule
end
