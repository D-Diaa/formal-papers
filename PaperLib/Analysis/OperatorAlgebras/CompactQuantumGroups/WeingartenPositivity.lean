module

public import PaperLib.Analysis.OperatorAlgebras.CompactQuantumGroups.ColoredJonesWenzl
import Mathlib.Algebra.Order.Star.Basic

/-!
# Isotypic Decomposition and Weingarten Kernel Positivity

This module establishes Schur orthogonality, the colored Jones–Wenzl isotypic decomposition of
`PaperLib.CStarAlgebra.tlHomSpace`, the matrix-entry factorization of the orthogonal projection
onto `PaperLib.CStarAlgebra.invPartSpan`, and positive semidefiniteness of the colored
Temperley–Lieb Weingarten kernel for `N ≥ 2`.

## Main definitions

- `PaperLib.CStarAlgebra.jwHomSpace`: the Jones–Wenzl morphism space `Hom_TL(σ, c) ∘ p_σ`.
- `PaperLib.CStarAlgebra.jwIsoBasis`: Hilbert–Schmidt orthonormal basis of `jwHomSpace N inv c σ`.

## Main results

- `PaperLib.CStarAlgebra.jwProj_comp_tlHom_comp_jwProj_eq_zero_of_len_ne`,
  `PaperLib.CStarAlgebra.jwProj_comp_tlHom_comp_jwProj_eq_zero_of_ne`, and
  `PaperLib.CStarAlgebra.jwProj_comp_tlHom_comp_jwProj`: Schur orthogonality of colored
  Jones–Wenzl projections.
- `PaperLib.CStarAlgebra.jwIsoBasis_resolution_of_id` and
  `PaperLib.CStarAlgebra.starProjection_invPartSpan_matrix_entry`: isotypic resolution of the
  identity and projection matrix-entry factorization.
- `PaperLib.CStarAlgebra.weingartenKernel_pos`: positive semidefiniteness of the colored
  Temperley–Lieb Weingarten kernel for `N ≥ 2`.

## References

- T. Banica, *Théorie des représentations du groupe quantique compact libre $O(n)$*,
  C. R. Acad. Sci. Paris Sér. I Math. **322** (1996), 241–244.
- T. Banica, *Le groupe quantique compact libre $U(n)$*,
  Commun. Math. Phys. **190** (1997), 143–172.
- T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*,
  Adv. Math. **222** (2009), 1461–1501.
-/

public section

namespace PaperLib.CStarAlgebra

open scoped ComplexOrder InnerProductSpace

/-! ### Section 1: Schur Orthogonality and Isotypic Decomposition -/

private theorem diagramOp_comp_jwProj_eq_zero_of_lt_right (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} {c : Fin k → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hlt : throughCount k ℓ π < ℓ) :
    (diagramOp N π).comp (jwProj N inv c') = 0 := by
  have hp := (isInvPairing_iff inv (invRevAppend inv c c') π).mp (mem_invPairings.mp hπ)
  have h2 := two_le_right_of_throughCount_lt hp.2.1 hlt
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rcases exists_innermost_right_cap N hπ hlt with ⟨p, hc, π', -, hdiag⟩
  rw [hdiag, ContinuousLinearMap.comp_assoc, capAdjCLM_comp_jwProj_eq_zero N hinv hc,
    ContinuousLinearMap.comp_zero]

private theorem jwProj_comp_diagramOp_eq_zero_of_lt_left (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} {c : Fin k → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c'))
    (hlt : throughCount k ℓ π < k) :
    (jwProj N inv c).comp (diagramOp N π) = 0 := by
  have hp := (isInvPairing_iff inv (invRevAppend inv c c') π).mp (mem_invPairings.mp hπ)
  have h2 := two_le_left_of_throughCount_lt hp.2.1 hlt
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rcases exists_innermost_left_cup N hinv hπ hlt with ⟨p, hc, π', -, hdiag⟩
  rw [hdiag, ← ContinuousLinearMap.comp_assoc, jwProj_comp_cupAdjCLM_eq_zero N hinv hc,
    ContinuousLinearMap.zero_comp]

/-- Off-diagonal Schur orthogonality (distinct lengths): any Temperley–Lieb morphism between words
of different lengths vanishes when sandwiched between Jones–Wenzl projections. -/
theorem jwProj_comp_tlHom_comp_jwProj_eq_zero_of_len_ne (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ : ℕ} (hne : k ≠ ℓ) {c : Fin k → α} {c' : Fin ℓ → α}
    {T : EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlHomSpace N inv c c') :
    (jwProj N inv c).comp (T.comp (jwProj N inv c')) = 0 := by
  rw [tlHomSpace_eq_span_diagramOp] at hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    have hp := (isInvPairing_iff inv (invRevAppend inv c c') π).mp (mem_invPairings.mp hπ)
    by_cases hltR : throughCount k ℓ π < ℓ
    · rw [diagramOp_comp_jwProj_eq_zero_of_lt_right N hinv hπ hltR, ContinuousLinearMap.comp_zero]
    · have hltL : throughCount k ℓ π < k := by
        have h1 := throughCount_le_left hp.2.1
        have h2 := throughCount_le_right hp.2.1
        omega
      rw [← ContinuousLinearMap.comp_assoc,
        jwProj_comp_diagramOp_eq_zero_of_lt_left N hinv hπ hltL, ContinuousLinearMap.zero_comp]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hx, hy, add_zero]
  | smul a x _ hx =>
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hx]
    ext v : 1
    simp

/-- Off-diagonal Schur orthogonality (distinct color words of equal length): any Temperley–Lieb
morphism between distinct color words vanishes when sandwiched between Jones–Wenzl projections. -/
theorem jwProj_comp_tlHom_comp_jwProj_eq_zero_of_ne (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c c' : Fin k → α} (hne : c ≠ c')
    {T : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlHomSpace N inv c c') :
    (jwProj N inv c).comp (T.comp (jwProj N inv c')) = 0 := by
  rw [tlHomSpace_eq_span_diagramOp] at hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    have hp := (isInvPairing_iff inv (invRevAppend inv c c') π).mp (mem_invPairings.mp hπ)
    by_cases hlt : throughCount k k π < k
    · rw [diagramOp_comp_jwProj_eq_zero_of_lt_right N hinv hπ hlt, ContinuousLinearMap.comp_zero]
    · have hfull : throughCount k k π = k :=
        le_antisymm (throughCount_le_left hp.2.1) (not_lt.mp hlt)
      exact (hne (eq_id_of_throughCount_eq N hinv hπ hfull).1).elim
  | zero => simp
  | add x y _ _ hx hy =>
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hx, hy, add_zero]
  | smul a x _ hx =>
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hx]
    ext v : 1
    simp

private theorem exists_smul_jwProj_of_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c : Fin k → α}
    {T : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlHomSpace N inv c c) :
    ∃ a : ℂ, (jwProj N inv c).comp (T.comp (jwProj N inv c)) = a • jwProj N inv c := by
  rw [tlHomSpace_eq_span_diagramOp] at hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    have hp := (isInvPairing_iff inv (invRevAppend inv c c) π).mp (mem_invPairings.mp hπ)
    by_cases hlt : throughCount k k π < k
    · refine ⟨0, ?_⟩
      rw [diagramOp_comp_jwProj_eq_zero_of_lt_right N hinv hπ hlt, ContinuousLinearMap.comp_zero]
      ext v : 1
      simp
    · have hfull : throughCount k k π = k :=
        le_antisymm (throughCount_le_left hp.2.1) (not_lt.mp hlt)
      have hid := (eq_id_of_throughCount_eq N hinv hπ hfull).2
      exact ⟨1, by rw [hid, ContinuousLinearMap.id_comp, jwProj_comp_jwProj, one_smul]⟩
  | zero =>
    refine ⟨0, ?_⟩
    ext v : 1
    simp
  | add x y _ _ hx hy =>
    rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ha, hb]
    ext v : 1
    simp [add_smul]
  | smul r x _ hx =>
    rcases hx with ⟨a, ha⟩
    exact ⟨r * a, by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ha, smul_smul]⟩

/-- Diagonal Schur's lemma: for `N ≥ 2` and `T ∈ tlHomSpace N inv c c`, the compression
`jwProj ∘ T ∘ jwProj` is a scalar multiple of `jwProj` determined by its normalized trace. -/
theorem jwProj_comp_tlHom_comp_jwProj {N : ℕ} (hN : 2 ≤ N) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c : Fin k → α}
    {T : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlHomSpace N inv c c) :
    (jwProj N inv c).comp (T.comp (jwProj N inv c)) =
      (LinearMap.trace ℂ _ ((jwProj N inv c).comp T).toLinearMap /
        (Module.finrank ℂ (jwSub N inv c) : ℂ)) • jwProj N inv c := by
  rcases exists_smul_jwProj_of_mem_tlHomSpace N hinv hT with ⟨a, ha⟩
  have htr : LinearMap.trace ℂ _ ((jwProj N inv c).comp T).toLinearMap =
      a * (Module.finrank ℂ (jwSub N inv c) : ℂ) := by
    have h1 : LinearMap.trace ℂ _ ((jwProj N inv c).comp (T.comp (jwProj N inv c))).toLinearMap =
        LinearMap.trace ℂ _ ((jwProj N inv c).comp T).toLinearMap := by
      have hcomm := LinearMap.trace_comp_comm' (R := ℂ)
        ((jwProj N inv c).comp T).toLinearMap (jwProj N inv c).toLinearMap
      have hlhs : ((jwProj N inv c).comp (T.comp (jwProj N inv c))).toLinearMap =
          (((jwProj N inv c).comp T).toLinearMap).comp (jwProj N inv c).toLinearMap := by
        ext x : 1
        rfl
      have hrhs : ((jwProj N inv c).toLinearMap).comp (((jwProj N inv c).comp T).toLinearMap) =
          ((jwProj N inv c).comp T).toLinearMap := by
        ext x : 1
        change (jwProj N inv c) ((jwProj N inv c) (T x)) = (jwProj N inv c) (T x)
        rw [← ContinuousLinearMap.comp_apply, jwProj_comp_jwProj]
      rw [hlhs, ← hcomm, hrhs]
    rw [← h1, ha]
    change LinearMap.trace ℂ _ (a • (jwProj N inv c).toLinearMap) = _
    rw [map_smul, smul_eq_mul, trace_jwProj_eq_finrank]
  have hd_ne : (Module.finrank ℂ (jwSub N inv c) : ℂ) ≠ 0 := by
    have h := trace_jwProj_ne_zero hN hinv c
    rwa [trace_jwProj_eq_finrank] at h
  rw [htr, mul_div_cancel_right₀ a hd_ne, ha]

/-- The isotypic morphism space `jwHomSpace N inv c σ`, consisting of Temperley–Lieb morphisms
`T ∈ tlHomSpace N inv c σ` fixed by right multiplication with `jwProj N inv σ`. -/
noncomputable def jwHomSpace (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    (c : Fin k → α) (σ : Fin s → α) :
    Submodule ℂ
      (EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)) where
  carrier := { T | T ∈ tlHomSpace N inv c σ ∧ T.comp (jwProj N inv σ) = T }
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := fun hS hT ↦
    ⟨Submodule.add_mem _ hS.1 hT.1, by rw [ContinuousLinearMap.add_comp, hS.2, hT.2]⟩
  smul_mem' := fun a _ hT ↦
    ⟨Submodule.smul_mem _ a hT.1, by rw [ContinuousLinearMap.smul_comp, hT.2]⟩

/-- Membership in `jwHomSpace N inv c σ` characterizes Temperley–Lieb morphisms right-fixed by
`jwProj N inv σ`. -/
theorem mem_jwHomSpace_iff (N : ℕ) {α : Type*} {inv : α → α} {k s : ℕ}
    {c : Fin k → α} {σ : Fin s → α}
    {T : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)} :
    T ∈ jwHomSpace N inv c σ ↔ T ∈ tlHomSpace N inv c σ ∧ T.comp (jwProj N inv σ) = T :=
  Iff.rfl

private noncomputable def jwBendEquiv (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    (c : Fin k → α) (σ : Fin s → α) :
    jwHomSpace N inv c σ ≃ₗ[ℂ]
      Submodule.map (bendOp N).toLinearMap (jwHomSpace N inv c σ) :=
  (bendOp N).submoduleMap (jwHomSpace N inv c σ)

private theorem finrank_jwBendSpace (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    (c : Fin k → α) (σ : Fin s → α) :
    Module.finrank ℂ (Submodule.map (bendOp N).toLinearMap (jwHomSpace N inv c σ)) =
      Module.finrank ℂ (jwHomSpace N inv c σ) :=
  (jwBendEquiv N inv c σ).symm.finrank_eq

/-- Canonical Hilbert–Schmidt orthonormal basis of `jwHomSpace N inv c σ`, obtained by pulling back
`stdOrthonormalBasis` along `bendOp N`. -/
noncomputable def jwIsoBasis (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    (c : Fin k → α) (σ : Fin s → α)
    (a : Fin (Module.finrank ℂ (jwHomSpace N inv c σ))) :
    EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N) :=
  (bendOp N).symm
    (stdOrthonormalBasis ℂ (Submodule.map (bendOp N).toLinearMap (jwHomSpace N inv c σ))
      (finCongr (finrank_jwBendSpace N inv c σ).symm a)).1

/-- Every basis element `jwIsoBasis N inv c σ a` lies in `jwHomSpace N inv c σ`. -/
theorem jwIsoBasis_mem (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    (c : Fin k → α) (σ : Fin s → α)
    (a : Fin (Module.finrank ℂ (jwHomSpace N inv c σ))) :
    jwIsoBasis N inv c σ a ∈ jwHomSpace N inv c σ := by
  have hmem := (stdOrthonormalBasis ℂ
    (Submodule.map (bendOp N).toLinearMap (jwHomSpace N inv c σ))
      (finCongr (finrank_jwBendSpace N inv c σ).symm a)).2
  rcases Submodule.mem_map.mp hmem with ⟨T, hT, hTeq⟩
  have heq : jwIsoBasis N inv c σ a = T := by
    rw [jwIsoBasis, ← hTeq]
    exact (bendOp N).symm_apply_apply T
  rwa [heq]

/-- The bent vectors of `jwIsoBasis N inv c σ` are orthonormal. -/
theorem inner_bendOp_jwIsoBasis (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    (c : Fin k → α) (σ : Fin s → α)
    (a a' : Fin (Module.finrank ℂ (jwHomSpace N inv c σ))) :
    ⟪bendOp N (jwIsoBasis N inv c σ a), bendOp N (jwIsoBasis N inv c σ a')⟫_ℂ =
      if a = a' then 1 else 0 := by
  set b := stdOrthonormalBasis ℂ (Submodule.map (bendOp N).toLinearMap (jwHomSpace N inv c σ))
  set e := finCongr (finrank_jwBendSpace N inv c σ).symm
  simp only [jwIsoBasis, LinearEquiv.apply_symm_apply]
  change ⟪b (e a), b (e a')⟫_ℂ = _
  by_cases h : a = a'
  · subst h
    simp only [↓reduceIte]
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 (e a)]
    simp
  · have hne : e a ≠ e a' := fun he ↦ h (e.injective he)
    simp only [h, ↓reduceIte]
    exact b.orthonormal.2 hne

/-- The basis `jwIsoBasis N inv c σ` is orthonormal for the Hilbert–Schmidt trace inner product. -/
theorem trace_adjoint_comp_jwIsoBasis (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    (c : Fin k → α) (σ : Fin s → α)
    (a a' : Fin (Module.finrank ℂ (jwHomSpace N inv c σ))) :
    LinearMap.trace ℂ _
        ((jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a')).toLinearMap =
      if a = a' then 1 else 0 := by
  rw [← inner_bendOp, inner_bendOp_jwIsoBasis]

private theorem jwIsoBasis_repr_sum (N : ℕ) {α : Type*} (inv : α → α) {k s : ℕ}
    {c : Fin k → α} {σ : Fin s → α}
    {X : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hX : X ∈ jwHomSpace N inv c σ) :
    ∑ a, LinearMap.trace ℂ _ ((jwIsoBasis N inv c σ a).adjoint.comp X).toLinearMap •
      jwIsoBasis N inv c σ a = X := by
  apply (bendOp N).injective
  rw [map_sum]
  set U := Submodule.map (bendOp N).toLinearMap (jwHomSpace N inv c σ)
  set b := stdOrthonormalBasis ℂ U
  set e := finCongr (finrank_jwBendSpace N inv c σ).symm
  have hXmem : bendOp N X ∈ U := Submodule.mem_map_of_mem hX
  have hrepr := congrArg Subtype.val (b.sum_repr' ⟨bendOp N X, hXmem⟩)
  rw [Submodule.coe_sum] at hrepr
  dsimp only at hrepr
  rw [← hrepr, ← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, ← inner_bendOp]
  simp only [jwIsoBasis, LinearEquiv.apply_symm_apply]
  rfl

/-- Off-diagonal Schur orthogonality of `jwIsoBasis` for distinct lengths. -/
theorem adjoint_jwIsoBasis_comp_jwIsoBasis_eq_zero_of_len_ne (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k s s' : ℕ} (hne : s ≠ s')
    {c : Fin k → α} {σ : Fin s → α} {σ' : Fin s' → α}
    (a : Fin (Module.finrank ℂ (jwHomSpace N inv c σ)))
    (a' : Fin (Module.finrank ℂ (jwHomSpace N inv c σ'))) :
    (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a') = 0 := by
  have h1 := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ a)
  have h2 := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ' a')
  have hadj1 : (jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint =
      (jwIsoBasis N inv c σ a).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint h1.2
    simpa [ContinuousLinearMap.adjoint_comp] using h
  have hmem : (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a') ∈
      tlHomSpace N inv σ σ' :=
    comp_mem_tlHomSpace N hinv (adjoint_mem_tlHomSpace N hinv h1.1) h2.1
  calc (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a')
      = ((jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint).comp
          ((jwIsoBasis N inv c σ' a').comp (jwProj N inv σ')) := by rw [hadj1, h2.2]
    _ = (jwProj N inv σ).comp
          (((jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a')).comp
            (jwProj N inv σ')) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = 0 := jwProj_comp_tlHom_comp_jwProj_eq_zero_of_len_ne N hinv hne hmem

/-- Off-diagonal Schur orthogonality of `jwIsoBasis` for distinct color words of equal length. -/
theorem adjoint_jwIsoBasis_comp_jwIsoBasis_eq_zero_of_ne (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k s : ℕ}
    {c : Fin k → α} {σ σ' : Fin s → α} (hne : σ ≠ σ')
    (a : Fin (Module.finrank ℂ (jwHomSpace N inv c σ)))
    (a' : Fin (Module.finrank ℂ (jwHomSpace N inv c σ'))) :
    (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a') = 0 := by
  have h1 := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ a)
  have h2 := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ' a')
  have hadj1 : (jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint =
      (jwIsoBasis N inv c σ a).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint h1.2
    simpa [ContinuousLinearMap.adjoint_comp] using h
  have hmem : (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a') ∈
      tlHomSpace N inv σ σ' :=
    comp_mem_tlHomSpace N hinv (adjoint_mem_tlHomSpace N hinv h1.1) h2.1
  calc (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a')
      = ((jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint).comp
          ((jwIsoBasis N inv c σ' a').comp (jwProj N inv σ')) := by rw [hadj1, h2.2]
    _ = (jwProj N inv σ).comp
          (((jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ' a')).comp
            (jwProj N inv σ')) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = 0 := jwProj_comp_tlHom_comp_jwProj_eq_zero_of_ne N hinv hne hmem

/-- Diagonal Schur orthogonality of `jwIsoBasis`: for `N ≥ 2`, `W_a^* ∘ W_{a'}` equals
`δ_{a, a'} d_σ⁻¹ • jwProj N inv σ`. -/
theorem adjoint_jwIsoBasis_comp_jwIsoBasis {N : ℕ} (hN : 2 ≤ N) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k s : ℕ} {c : Fin k → α} {σ : Fin s → α}
    (a a' : Fin (Module.finrank ℂ (jwHomSpace N inv c σ))) :
    (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a') =
      if a = a' then ((Module.finrank ℂ (jwSub N inv σ) : ℂ)⁻¹) • jwProj N inv σ else 0 := by
  have h1 := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ a)
  have h2 := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ a')
  have hadj1 : (jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint =
      (jwIsoBasis N inv c σ a).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint h1.2
    simpa [ContinuousLinearMap.adjoint_comp] using h
  have hmem : (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a') ∈
      tlHomSpace N inv σ σ :=
    comp_mem_tlHomSpace N hinv (adjoint_mem_tlHomSpace N hinv h1.1) h2.1
  have hsand : (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a') =
      (jwProj N inv σ).comp
        (((jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a')).comp
          (jwProj N inv σ)) := by
    calc (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a')
        = ((jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint).comp
            ((jwIsoBasis N inv c σ a').comp (jwProj N inv σ)) := by rw [hadj1, h2.2]
      _ = _ := by simp only [ContinuousLinearMap.comp_assoc]
  rw [hsand, jwProj_comp_tlHom_comp_jwProj hN hinv hmem]
  have hleft : (jwProj N inv σ).comp
      ((jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a')) =
      (jwIsoBasis N inv c σ a).adjoint.comp (jwIsoBasis N inv c σ a') := by
    rw [← ContinuousLinearMap.comp_assoc, hadj1]
  rw [hleft, trace_adjoint_comp_jwIsoBasis]
  split_ifs <;> simp [div_eq_mul_inv]

private theorem jwHomSpace_eq_bot_of_gt (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k s : ℕ} (hgt : k < s) (c : Fin k → α) (σ : Fin s → α) :
    jwHomSpace N inv c σ = ⊥ := by
  rw [eq_bot_iff]
  intro T hT
  rcases (mem_jwHomSpace_iff N).mp hT with ⟨hTl, hTp⟩
  rw [Submodule.mem_bot, ← hTp]
  clear hT hTp
  rw [tlHomSpace_eq_span_diagramOp] at hTl
  induction hTl using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    have hp := (isInvPairing_iff inv (invRevAppend inv c σ) π).mp (mem_invPairings.mp hπ)
    exact diagramOp_comp_jwProj_eq_zero_of_lt_right N hinv hπ
      ((throughCount_le_left hp.2.1).trans_lt hgt)
  | zero => simp
  | add x y _ _ hx hy => rw [ContinuousLinearMap.add_comp, hx, hy, add_zero]
  | smul a x _ hx => rw [ContinuousLinearMap.smul_comp, hx, smul_zero]

private theorem jwHomSpace_eq_bot_of_ne (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c σ : Fin k → α} (hne : c ≠ σ) :
    jwHomSpace N inv c σ = ⊥ := by
  rw [eq_bot_iff]
  intro T hT
  rcases (mem_jwHomSpace_iff N).mp hT with ⟨hTl, hTp⟩
  rw [Submodule.mem_bot, ← hTp]
  clear hT hTp
  rw [tlHomSpace_eq_span_diagramOp] at hTl
  induction hTl using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    have hp := (isInvPairing_iff inv (invRevAppend inv c σ) π).mp (mem_invPairings.mp hπ)
    by_cases hlt : throughCount k k π < k
    · exact diagramOp_comp_jwProj_eq_zero_of_lt_right N hinv hπ hlt
    · have hfull : throughCount k k π = k :=
        le_antisymm (throughCount_le_left hp.2.1) (not_lt.mp hlt)
      exact (hne (eq_id_of_throughCount_eq N hinv hπ hfull).1).elim
  | zero => simp
  | add x y _ _ hx hy => rw [ContinuousLinearMap.add_comp, hx, hy, add_zero]
  | smul a x _ hx => rw [ContinuousLinearMap.smul_comp, hx, smul_zero]

private theorem jwHomSpace_self_sum_eq_jwProj {N : ℕ} (hN : 2 ≤ N) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    (Module.finrank ℂ (jwSub N inv c) : ℂ) •
      ∑ a, (jwIsoBasis N inv c c a).comp (jwIsoBasis N inv c c a).adjoint = jwProj N inv c := by
  have hmem_self : jwProj N inv c ∈ jwHomSpace N inv c c :=
    ⟨jwProj_mem_tlHomSpace N hinv c, jwProj_comp_jwProj N inv c⟩
  have hspan : jwHomSpace N inv c c = Submodule.span ℂ {jwProj N inv c} := by
    apply le_antisymm
    · intro T hT
      rcases (mem_jwHomSpace_iff N).mp hT with ⟨hTl, hTp⟩
      have hdecomp : T = (jwProj N inv c).comp (T.comp (jwProj N inv c)) := by
        have hlow : (ContinuousLinearMap.id ℂ _ - jwProj N inv c).comp T ∈ tlLowSpan N inv c :=
          comp_mem_tlLowSpan_right N hinv (id_sub_jwProj_mem_tlLowSpan N hinv c) hTl
        have h0 := comp_jwProj_eq_zero_of_mem_tlLowSpan N hinv hlow
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, sub_eq_zero] at h0
        exact hTp.symm.trans h0
      rcases exists_smul_jwProj_of_mem_tlHomSpace N hinv hTl with ⟨a, ha⟩
      rw [hdecomp, ha]
      exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hmem_self
  have hne : jwProj N inv c ≠ 0 := by
    intro h0
    have htr := trace_jwProj_ne_zero hN hinv c
    rw [h0] at htr
    simp at htr
  have hdim : Module.finrank ℂ (jwHomSpace N inv c c) = 1 := by
    rw [hspan, finrank_span_singleton hne]
  have hd_ne : (Module.finrank ℂ (jwSub N inv c) : ℂ) ≠ 0 := by
    have h := trace_jwProj_ne_zero hN hinv c
    rwa [trace_jwProj_eq_finrank] at h
  have hsum : ∀ a : Fin (Module.finrank ℂ (jwHomSpace N inv c c)),
      (jwIsoBasis N inv c c a).comp (jwIsoBasis N inv c c a).adjoint =
        ((Module.finrank ℂ (jwSub N inv c) : ℂ)⁻¹) • jwProj N inv c := fun a ↦ by
    have hma : jwIsoBasis N inv c c a ∈ Submodule.span ℂ {jwProj N inv c} :=
      hspan ▸ jwIsoBasis_mem N inv c c a
    rcases Submodule.mem_span_singleton.mp hma with ⟨z, hz⟩
    have hnorm : star z * z * (Module.finrank ℂ (jwSub N inv c) : ℂ) = 1 := by
      have htr := trace_adjoint_comp_jwIsoBasis N inv c c a a
      simp only [↓reduceIte] at htr
      rw [← hz, map_smulₛₗ, adjoint_jwProj, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, jwProj_comp_jwProj, smul_smul] at htr
      change LinearMap.trace ℂ _ ((star z * z) • (jwProj N inv c).toLinearMap) = 1 at htr
      rwa [map_smul, smul_eq_mul, trace_jwProj_eq_finrank] at htr
    have hzz : z * star z = (Module.finrank ℂ (jwSub N inv c) : ℂ)⁻¹ := by
      rw [mul_comm]
      exact eq_inv_of_mul_eq_one_left hnorm
    rw [← hz, map_smulₛₗ, adjoint_jwProj, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, jwProj_comp_jwProj, smul_smul]
    change (z * star z) • jwProj N inv c = _
    rw [hzz]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, one_smul, smul_smul,
    mul_inv_cancel₀ hd_ne, one_smul]

private theorem clm_comp_sum {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (T : F →L[ℂ] G) (f : ι → (E →L[ℂ] F)) :
    T.comp (∑ i ∈ s, f i) = ∑ i ∈ s, T.comp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih]

private theorem clm_sum_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (f : ι → (F →L[ℂ] G)) (T : E →L[ℂ] F) :
    (∑ i ∈ s, f i).comp T = ∑ i ∈ s, (f i).comp T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih]

private theorem resolution_of_id_self {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Fintype α]
    {inv : α → α} (hinv : Function.Involutive inv) :
    ∀ k : ℕ, ∀ c : Fin k → α,
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k → Fin N)) =
        ∑ σ : (Σ d : Fin (k + 1), Fin d.1 → α),
          (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) •
            ∑ a, (jwIsoBasis N inv c σ.2 a).comp (jwIsoBasis N inv c σ.2 a).adjoint := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c
    let F : (Σ d : Fin (k + 1), Fin d.1 → α) →
        (EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)) :=
      fun σ ↦ (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) •
        ∑ a, (jwIsoBasis N inv c σ.2 a).comp (jwIsoBasis N inv c σ.2 a).adjoint
    let Q : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N) :=
      ∑ d : Fin k, ∑ σ : Fin d.1 → α,
        (Module.finrank ℂ (jwSub N inv σ) : ℂ) •
          ∑ a, (jwIsoBasis N inv c σ a).comp (jwIsoBasis N inv c σ a).adjoint
    have hsplit : ∑ σ : (Σ d : Fin (k + 1), Fin d.1 → α), F σ = Q + jwProj N inv c := by
      rw [Fintype.sum_sigma, Fin.sum_univ_castSucc]
      congr 1
      change ∑ σ : Fin k → α, (Module.finrank ℂ (jwSub N inv σ) : ℂ) •
        ∑ a, (jwIsoBasis N inv c σ a).comp (jwIsoBasis N inv c σ a).adjoint = jwProj N inv c
      rw [Finset.sum_eq_single c]
      · exact jwHomSpace_self_sum_eq_jwProj hN hinv c
      · intro σ _ hne
        have hbot := jwHomSpace_eq_bot_of_ne N hinv hne.symm
        have h0 : Module.finrank ℂ (jwHomSpace N inv c σ) = 0 := by rw [hbot]; simp
        have hempty : IsEmpty (Fin (Module.finrank ℂ (jwHomSpace N inv c σ))) := by
          rw [h0]; infer_instance
        simp
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    have hQ_mem : Q ∈ tlLowSpan N inv c := by
      refine Submodule.sum_mem _ fun d _ ↦ Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ ?_)
      have ha := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ a)
      rw [tlLowSpan_def]
      exact Submodule.subset_span ⟨d.1, d.2, σ, jwIsoBasis N inv c σ a,
        (jwIsoBasis N inv c σ a).adjoint, ha.1, adjoint_mem_tlHomSpace N hinv ha.1, rfl⟩
    have hQ_on_jw : ∀ (s : ℕ) (hs : s < k) (τ : Fin s → α)
        (X : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)),
        X ∈ jwHomSpace N inv c τ → Q.comp X = X := by
      intro s hs τ X hX
      rcases (mem_jwHomSpace_iff N).mp hX with ⟨hXtl, hXp⟩
      simp only [Q, clm_sum_comp, ContinuousLinearMap.smul_comp]
      rw [Finset.sum_eq_single (⟨s, hs⟩ : Fin k)]
      · rw [Finset.sum_eq_single τ]
        · have hd_ne : (Module.finrank ℂ (jwSub N inv τ) : ℂ) ≠ 0 := by
            have h := trace_jwProj_ne_zero hN hinv τ
            rwa [trace_jwProj_eq_finrank] at h
          rw [Finset.smul_sum]
          have hterm : ∀ a : Fin (Module.finrank ℂ (jwHomSpace N inv c τ)),
              (Module.finrank ℂ (jwSub N inv τ) : ℂ) •
                (((jwIsoBasis N inv c τ a).comp (jwIsoBasis N inv c τ a).adjoint).comp X) =
              LinearMap.trace ℂ _ ((jwIsoBasis N inv c τ a).adjoint.comp X).toLinearMap •
                jwIsoBasis N inv c τ a := fun a ↦ by
            have ha := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c τ a)
            have hadj : (jwProj N inv τ).comp (jwIsoBasis N inv c τ a).adjoint =
                (jwIsoBasis N inv c τ a).adjoint := by
              have h := congrArg ContinuousLinearMap.adjoint ha.2
              simpa [ContinuousLinearMap.adjoint_comp] using h
            have hmemM : (jwIsoBasis N inv c τ a).adjoint.comp X ∈ tlHomSpace N inv τ τ :=
              comp_mem_tlHomSpace N hinv (adjoint_mem_tlHomSpace N hinv ha.1) hXtl
            have hM : (jwIsoBasis N inv c τ a).adjoint.comp X =
                (LinearMap.trace ℂ _ ((jwIsoBasis N inv c τ a).adjoint.comp X).toLinearMap /
                  (Module.finrank ℂ (jwSub N inv τ) : ℂ)) • jwProj N inv τ := by
              calc (jwIsoBasis N inv c τ a).adjoint.comp X
                  = ((jwProj N inv τ).comp (jwIsoBasis N inv c τ a).adjoint).comp
                      (X.comp (jwProj N inv τ)) := by rw [hadj, hXp]
                _ = (jwProj N inv τ).comp
                      (((jwIsoBasis N inv c τ a).adjoint.comp X).comp (jwProj N inv τ)) := by
                    simp only [ContinuousLinearMap.comp_assoc]
                _ = _ := by
                    rw [jwProj_comp_tlHom_comp_jwProj hN hinv hmemM,
                      ← ContinuousLinearMap.comp_assoc, hadj]
            conv_lhs =>
              rw [ContinuousLinearMap.comp_assoc, hM, ContinuousLinearMap.comp_smul, ha.2,
                smul_smul, mul_div_cancel₀ _ hd_ne]
          simp_rw [hterm]
          exact jwIsoBasis_repr_sum N inv hX
        · intro σ _ hne
          rw [Finset.sum_eq_zero, smul_zero]
          intro a _
          have ha := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ a)
          have hadj : (jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint =
              (jwIsoBasis N inv c σ a).adjoint := by
            have h := congrArg ContinuousLinearMap.adjoint ha.2
            simpa [ContinuousLinearMap.adjoint_comp] using h
          have hmemM : (jwIsoBasis N inv c σ a).adjoint.comp X ∈ tlHomSpace N inv σ τ :=
            comp_mem_tlHomSpace N hinv (adjoint_mem_tlHomSpace N hinv ha.1) hXtl
          have h0 : (jwIsoBasis N inv c σ a).adjoint.comp X = 0 := by
            calc (jwIsoBasis N inv c σ a).adjoint.comp X
                = ((jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint).comp
                    (X.comp (jwProj N inv τ)) := by rw [hadj, hXp]
              _ = (jwProj N inv σ).comp
                    (((jwIsoBasis N inv c σ a).adjoint.comp X).comp (jwProj N inv τ)) := by
                  simp only [ContinuousLinearMap.comp_assoc]
              _ = 0 := jwProj_comp_tlHom_comp_jwProj_eq_zero_of_ne N hinv hne hmemM
          rw [ContinuousLinearMap.comp_assoc, h0, ContinuousLinearMap.comp_zero]
        · intro hτ; exact (hτ (Finset.mem_univ τ)).elim
      · intro d _ hne
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        rw [Finset.sum_eq_zero, smul_zero]
        intro a _
        have ha := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ a)
        have hadj : (jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint =
            (jwIsoBasis N inv c σ a).adjoint := by
          have h := congrArg ContinuousLinearMap.adjoint ha.2
          simpa [ContinuousLinearMap.adjoint_comp] using h
        have hmemM : (jwIsoBasis N inv c σ a).adjoint.comp X ∈ tlHomSpace N inv σ τ :=
          comp_mem_tlHomSpace N hinv (adjoint_mem_tlHomSpace N hinv ha.1) hXtl
        have hne_val : d.1 ≠ s := fun h ↦ hne (Fin.ext h)
        have h0 : (jwIsoBasis N inv c σ a).adjoint.comp X = 0 := by
          calc (jwIsoBasis N inv c σ a).adjoint.comp X
              = ((jwProj N inv σ).comp (jwIsoBasis N inv c σ a).adjoint).comp
                  (X.comp (jwProj N inv τ)) := by rw [hadj, hXp]
            _ = (jwProj N inv σ).comp
                  (((jwIsoBasis N inv c σ a).adjoint.comp X).comp (jwProj N inv τ)) := by
                simp only [ContinuousLinearMap.comp_assoc]
            _ = 0 := jwProj_comp_tlHom_comp_jwProj_eq_zero_of_len_ne N hinv hne_val hmemM
        rw [ContinuousLinearMap.comp_assoc, h0, ContinuousLinearMap.comp_zero]
      · intro hd; exact (hd (Finset.mem_univ _)).elim
    have hQ_fix : ∀ T ∈ tlLowSpan N inv c, Q.comp T = T := by
      intro T hT
      rw [tlLowSpan_def] at hT
      induction hT using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨s, hs, w, A, B, hA, -, rfl⟩
        have hQA : Q.comp A = A := by
          have hid_w := ih s hs w
          conv_lhs => rw [← ContinuousLinearMap.comp_id A, hid_w]
          conv_rhs => rw [← ContinuousLinearMap.comp_id A, hid_w]
          simp only [clm_comp_sum, ContinuousLinearMap.comp_smul]
          refine Finset.sum_congr rfl fun τ _ ↦ congrArg _ (Finset.sum_congr rfl fun b _ ↦ ?_)
          have hb := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv w τ.2 b)
          have hXmem : A.comp (jwIsoBasis N inv w τ.2 b) ∈ jwHomSpace N inv c τ.2 :=
            ⟨comp_mem_tlHomSpace N hinv hA hb.1,
              by rw [ContinuousLinearMap.comp_assoc, hb.2]⟩
          have hlt : τ.1.1 < k := lt_of_le_of_lt (Nat.le_of_lt_succ τ.1.2) hs
          rw [← ContinuousLinearMap.comp_assoc A, ← ContinuousLinearMap.comp_assoc Q,
            hQ_on_jw τ.1.1 hlt τ.2 _ hXmem]
        rw [← ContinuousLinearMap.comp_assoc, hQA]
      | zero => simp
      | add x y _ _ hx hy => rw [ContinuousLinearMap.comp_add, hx, hy]
      | smul a x _ hx => rw [ContinuousLinearMap.comp_smul, hx]
    set e := ContinuousLinearMap.id ℂ _ - jwProj N inv c
    have he_mem : e ∈ tlLowSpan N inv c := id_sub_jwProj_mem_tlLowSpan N hinv c
    have hQe : Q = e := by
      have hQcomp : Q.comp e = Q := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
          comp_jwProj_eq_zero_of_mem_tlLowSpan N hinv hQ_mem, sub_zero]
      exact hQcomp.symm.trans (hQ_fix e he_mem)
    rw [hsplit, hQe, sub_add_cancel]

/-- Isotypic resolution of the identity on `(ℂ^N)^{⊗ k}` for any cutoff `K ≥ k`. -/
theorem jwIsoBasis_resolution_of_id {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Fintype α]
    {inv : α → α} (hinv : Function.Involutive inv) {k K : ℕ} (hkK : k ≤ K) (c : Fin k → α) :
    ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k → Fin N)) =
      ∑ σ : (Σ d : Fin (K + 1), Fin d.1 → α),
        (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) •
          ∑ a, (jwIsoBasis N inv c σ.2 a).comp (jwIsoBasis N inv c σ.2 a).adjoint := by
  classical
  rw [resolution_of_id_self hN hinv k c, Fintype.sum_sigma, Fintype.sum_sigma]
  symm
  rw [← Finset.sum_subset (Finset.filter_subset (fun d : Fin (K + 1) ↦ d.1 ≤ k) Finset.univ)]
  · refine Finset.sum_bij (fun d hd ↦ (⟨d.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hd).2⟩ :
        Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro d₁ _ d₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro d _
      exact ⟨⟨d.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ d.2⟩,
        Fin.ext rfl⟩
    · intro d _; rfl
  · intro d _ hd
    have hgt : k < d.1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hd
      exact hd
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hbot := jwHomSpace_eq_bot_of_gt N hinv hgt c σ
    have h0 : Module.finrank ℂ (jwHomSpace N inv c σ) = 0 := by rw [hbot]; simp
    have hempty : IsEmpty (Fin (Module.finrank ℂ (jwHomSpace N inv c σ))) := by
      rw [h0]; infer_instance
    simp

private theorem starProjection_eq_sum_of_orthonormal_span {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Submodule ℂ H) [U.HasOrthogonalProjection] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → H) (hv_mem : ∀ x, v x ∈ U)
    (hv_orth : ∀ x y, ⟪v x, v y⟫_ℂ = if x = y then 1 else 0)
    (hv_span : U ≤ Submodule.span ℂ (Set.range v)) (w : H) :
    U.starProjection w = ∑ x : ι, ⟪v x, w⟫_ℂ • v x := by
  set P := ∑ x : ι, ⟪v x, w⟫_ℂ • v x
  have hP_mem : P ∈ U := Submodule.sum_mem U fun x _ ↦ Submodule.smul_mem U _ (hv_mem x)
  have horth : w - P ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu_span : u ∈ Submodule.span ℂ (Set.range v) := hv_span hu
    clear hu
    induction hu_span using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨y, rfl⟩
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ x : ι, ⟪v y, ⟪v x, w⟫_ℂ • v x⟫_ℂ = ⟪v y, w⟫_ℂ := by
        simp_rw [inner_smul_right, hv_orth]
        simp
      rw [hsum, sub_self]
    | zero => simp
    | add z₁ z₂ _ _ hz₁ hz₂ => rw [inner_add_left, hz₁, hz₂, add_zero]
    | smul a z _ hz => rw [inner_smul_left, hz, mul_zero]
  have hw : w = P + (w - P) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hw]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hP_mem,
    (Submodule.starProjection_apply_eq_zero_iff U).mpr horth, add_zero]

private theorem inner_single_one_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (v : EuclideanSpace ℂ ι) : ⟪EuclideanSpace.single i (1 : ℂ), v⟫_ℂ = v i := by
  rw [EuclideanSpace.inner_single_left]; simp

private theorem sum_smul_single_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : ∑ j : ι, v j • EuclideanSpace.single j (1 : ℂ) = v := by
  ext i; simp [Pi.single_apply]

private abbrev SectorIdx (α : Type*) (K : ℕ) :=
  Σ d : Fin (K + 1), Fin d.1 → α

private abbrev IsoIdx (N : ℕ) {α : Type*} (inv : α → α) {k ℓ : ℕ} (K : ℕ)
    (c : Fin k → α) (c' : Fin ℓ → α) :=
  Σ σ : SectorIdx α K,
    Fin (Module.finrank ℂ (jwHomSpace N inv c σ.2)) ×
    Fin (Module.finrank ℂ (jwHomSpace N inv c' σ.2))

private noncomputable def isoSectorOp (N : ℕ) {α : Type*} (inv : α → α) {k ℓ K : ℕ}
    (c : Fin k → α) (c' : Fin ℓ → α) (x : IsoIdx N inv K c c') :
    EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N) :=
  ((Real.sqrt (Module.finrank ℂ (jwSub N inv x.1.2)) : ℝ) : ℂ) •
    (jwIsoBasis N inv c x.1.2 x.2.1).comp (jwIsoBasis N inv c' x.1.2 x.2.2).adjoint

private noncomputable def isoSectorVec (N : ℕ) {α : Type*} (inv : α → α) {k ℓ K : ℕ}
    (c : Fin k → α) (c' : Fin ℓ → α) (x : IsoIdx N inv K c c') :
    EuclideanSpace ℂ (Fin (k + ℓ) → Fin N) :=
  bendOp N (isoSectorOp N inv c c' x)

private theorem sqrt_finrank_jwSub_mul_self (N : ℕ) {α : Type*} (inv : α → α) {s : ℕ}
    (σ : Fin s → α) :
    ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ)) : ℝ) : ℂ) *
      ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ)) : ℝ) : ℂ) =
    (Module.finrank ℂ (jwSub N inv σ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private theorem isoSectorVec_mem (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ K : ℕ} (c : Fin k → α) (c' : Fin ℓ → α)
    (x : IsoIdx N inv K c c') :
    isoSectorVec N inv c c' x ∈ invPartSpan N inv (invRevAppend inv c c') := by
  rw [isoSectorVec, ← mem_tlHomSpace_iff]
  have ha := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c x.1.2 x.2.1)
  have hb := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c' x.1.2 x.2.2)
  exact Submodule.smul_mem _ _
    (comp_mem_tlHomSpace N hinv ha.1 (adjoint_mem_tlHomSpace N hinv hb.1))

private theorem adjoint_smul_comp_adjoint {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (r : ℝ) (A : H₂ →L[ℂ] H₃) (B : H₂ →L[ℂ] H₁) :
    ((r : ℂ) • A.comp B.adjoint).adjoint = (r : ℂ) • B.comp A.adjoint := by
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    Complex.conj_ofReal]

private theorem isoSectorVec_orth {N : ℕ} (hN : 2 ≤ N) {α : Type*} [DecidableEq α] {inv : α → α}
    (hinv : Function.Involutive inv) {k ℓ K : ℕ} (c : Fin k → α) (c' : Fin ℓ → α)
    (x y : IsoIdx N inv K c c') :
    ⟪isoSectorVec N inv c c' x, isoSectorVec N inv c c' y⟫_ℂ =
      if x = y then 1 else 0 := by
  rcases x with ⟨σ₁, a₁, b₁⟩
  rcases y with ⟨σ₂, a₂, b₂⟩
  rw [isoSectorVec, isoSectorVec, inner_bendOp]
  have hadj : (isoSectorOp N inv c c' ⟨σ₁, (a₁, b₁)⟩).adjoint =
      ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ₁.2)) : ℝ) : ℂ) •
        (jwIsoBasis N inv c' σ₁.2 b₁).comp (jwIsoBasis N inv c σ₁.2 a₁).adjoint :=
    adjoint_smul_comp_adjoint (Real.sqrt (Module.finrank ℂ (jwSub N inv σ₁.2)))
      (jwIsoBasis N inv c σ₁.2 a₁) (jwIsoBasis N inv c' σ₁.2 b₁)
  have hcomp : (isoSectorOp N inv c c' ⟨σ₁, (a₁, b₁)⟩).adjoint.comp
      (isoSectorOp N inv c c' ⟨σ₂, (a₂, b₂)⟩) =
      (((Real.sqrt (Module.finrank ℂ (jwSub N inv σ₁.2)) : ℝ) : ℂ) *
        ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ₂.2)) : ℝ) : ℂ)) •
      (jwIsoBasis N inv c' σ₁.2 b₁).comp
        (((jwIsoBasis N inv c σ₁.2 a₁).adjoint.comp (jwIsoBasis N inv c σ₂.2 a₂)).comp
          (jwIsoBasis N inv c' σ₂.2 b₂).adjoint) := by
    rw [hadj]
    simp only [isoSectorOp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_smul, ContinuousLinearMap.comp_assoc]
    congr 1
    ring
  rw [hcomp]
  by_cases hσ : σ₁ = σ₂
  · subst hσ
    rw [adjoint_jwIsoBasis_comp_jwIsoBasis hN hinv a₁ a₂]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, sqrt_finrank_jwSub_mul_self, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, smul_smul]
      have hd_ne : (Module.finrank ℂ (jwSub N inv σ₁.2) : ℂ) ≠ 0 := by
        have h := trace_jwProj_ne_zero hN hinv σ₁.2
        rwa [trace_jwProj_eq_finrank] at h
      rw [mul_inv_cancel₀ hd_ne, one_smul]
      have hb1 := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c' σ₁.2 b₁)
      rw [← ContinuousLinearMap.comp_assoc, hb1.2]
      have hcomm := LinearMap.trace_comp_comm' (R := ℂ)
        (jwIsoBasis N inv c' σ₁.2 b₂).adjoint.toLinearMap
        (jwIsoBasis N inv c' σ₁.2 b₁).toLinearMap
      change LinearMap.trace ℂ _
        ((jwIsoBasis N inv c' σ₁.2 b₁).toLinearMap.comp
          (jwIsoBasis N inv c' σ₁.2 b₂).adjoint.toLinearMap) = _
      rw [hcomm]
      have htr := trace_adjoint_comp_jwIsoBasis N inv c' σ₁.2 b₂ b₁
      change LinearMap.trace ℂ _
        ((jwIsoBasis N inv c' σ₁.2 b₂).adjoint.comp (jwIsoBasis N inv c' σ₁.2 b₁)).toLinearMap =
        _
      rw [htr]
      by_cases hb : b₁ = b₂
      · simp [hb]
      · have hb' : b₂ ≠ b₁ := Ne.symm hb
        simp [hb, hb']
    · have hne : (⟨σ₁, (a₁, b₁)⟩ : IsoIdx N inv K c c') ≠ ⟨σ₁, (a₂, b₂)⟩ := fun h ↦ by
        have := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        exact ha (Prod.mk.inj this).1
      simp [ha, hne]
  · have hne : (⟨σ₁, (a₁, b₁)⟩ : IsoIdx N inv K c c') ≠ ⟨σ₂, (a₂, b₂)⟩ := fun h ↦
      hσ (Sigma.mk.inj_iff.mp h).1
    have hmid : (jwIsoBasis N inv c σ₁.2 a₁).adjoint.comp (jwIsoBasis N inv c σ₂.2 a₂) = 0 := by
      rcases σ₁ with ⟨d₁, σ₁⟩; rcases σ₂ with ⟨d₂, σ₂⟩
      by_cases hd : d₁.1 = d₂.1
      · have hd' : d₁ = d₂ := Fin.ext hd
        subst hd'
        have hσne : σ₁ ≠ σ₂ := fun h ↦ hσ (by rw [h])
        exact adjoint_jwIsoBasis_comp_jwIsoBasis_eq_zero_of_ne N hinv hσne a₁ a₂
      · exact adjoint_jwIsoBasis_comp_jwIsoBasis_eq_zero_of_len_ne N hinv hd a₁ a₂
    simp [hmid, hne]

private theorem invPartSpan_le_span_isoSectorVec {N : ℕ} (hN : 2 ≤ N)
    {α : Type*} [Finite α] {inv : α → α} (hinv : Function.Involutive inv)
    {k ℓ K : ℕ} (hkK : k ≤ K) (hℓK : ℓ ≤ K) (c : Fin k → α) (c' : Fin ℓ → α) :
    invPartSpan N inv (invRevAppend inv c c') ≤
      Submodule.span ℂ (Set.range (isoSectorVec N inv (K := K) c c')) := by
  let _ : Fintype α := Fintype.ofFinite α
  classical
  intro ξ hξ
  let T := (bendOp N).symm ξ
  have hT : T ∈ tlHomSpace N inv c c' := by
    rw [mem_tlHomSpace_iff]
    simpa [T] using hξ
  have hT_id : T = (ContinuousLinearMap.id ℂ _).comp (T.comp (ContinuousLinearMap.id ℂ _)) := by
    simp
  have hT_exp : T ∈ Submodule.span ℂ (Set.range (isoSectorOp N inv (K := K) c c')) := by
    rw [hT_id, jwIsoBasis_resolution_of_id hN hinv hkK c,
      jwIsoBasis_resolution_of_id hN hinv hℓK c']
    simp only [clm_sum_comp, ContinuousLinearMap.smul_comp]
    refine Submodule.sum_mem _ fun σ₁ _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun a _ ↦ ?_)
    simp only [clm_comp_sum, ContinuousLinearMap.comp_smul]
    refine Submodule.sum_mem _ fun σ₂ _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun b _ ↦ ?_)
    have ha := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c σ₁.2 a)
    have hb := (mem_jwHomSpace_iff N).mp (jwIsoBasis_mem N inv c' σ₂.2 b)
    have hadj : (jwProj N inv σ₁.2).comp (jwIsoBasis N inv c σ₁.2 a).adjoint =
        (jwIsoBasis N inv c σ₁.2 a).adjoint := by
      have h := congrArg ContinuousLinearMap.adjoint ha.2
      simpa [ContinuousLinearMap.adjoint_comp] using h
    have hmemM : (jwIsoBasis N inv c σ₁.2 a).adjoint.comp (T.comp (jwIsoBasis N inv c' σ₂.2 b)) ∈
        tlHomSpace N inv σ₁.2 σ₂.2 :=
      comp_mem_tlHomSpace N hinv (adjoint_mem_tlHomSpace N hinv ha.1)
        (comp_mem_tlHomSpace N hinv hT hb.1)
    have hreassoc : ((jwIsoBasis N inv c σ₁.2 a).comp (jwIsoBasis N inv c σ₁.2 a).adjoint).comp
        (T.comp ((jwIsoBasis N inv c' σ₂.2 b).comp (jwIsoBasis N inv c' σ₂.2 b).adjoint)) =
        (jwIsoBasis N inv c σ₁.2 a).comp
          (((jwIsoBasis N inv c σ₁.2 a).adjoint.comp (T.comp (jwIsoBasis N inv c' σ₂.2 b))).comp
            (jwIsoBasis N inv c' σ₂.2 b).adjoint) := by
      simp only [ContinuousLinearMap.comp_assoc]
    rw [hreassoc]
    by_cases hσ : σ₁ = σ₂
    · subst hσ
      have hM : (jwIsoBasis N inv c σ₁.2 a).adjoint.comp (T.comp (jwIsoBasis N inv c' σ₁.2 b)) =
          (LinearMap.trace ℂ _ ((jwIsoBasis N inv c σ₁.2 a).adjoint.comp
            (T.comp (jwIsoBasis N inv c' σ₁.2 b))).toLinearMap /
            (Module.finrank ℂ (jwSub N inv σ₁.2) : ℂ)) • jwProj N inv σ₁.2 := by
        calc (jwIsoBasis N inv c σ₁.2 a).adjoint.comp (T.comp (jwIsoBasis N inv c' σ₁.2 b))
            = ((jwProj N inv σ₁.2).comp (jwIsoBasis N inv c σ₁.2 a).adjoint).comp
                ((T.comp (jwIsoBasis N inv c' σ₁.2 b)).comp (jwProj N inv σ₁.2)) := by
              rw [hadj, ContinuousLinearMap.comp_assoc, hb.2]
          _ = (jwProj N inv σ₁.2).comp
                (((jwIsoBasis N inv c σ₁.2 a).adjoint.comp
                  (T.comp (jwIsoBasis N inv c' σ₁.2 b))).comp (jwProj N inv σ₁.2)) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = _ := by
              rw [jwProj_comp_tlHom_comp_jwProj hN hinv hmemM,
                ← ContinuousLinearMap.comp_assoc, hadj]
      have hmid_simp : (jwIsoBasis N inv c σ₁.2 a).comp
          ((jwProj N inv σ₁.2).comp (jwIsoBasis N inv c' σ₁.2 b).adjoint) =
          (jwIsoBasis N inv c σ₁.2 a).comp (jwIsoBasis N inv c' σ₁.2 b).adjoint := by
        rw [← ContinuousLinearMap.comp_assoc, ha.2]
      rw [hM, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hmid_simp]
      have hsq_ne : ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ₁.2)) : ℝ) : ℂ) ≠ 0 := by
        have h1 := one_le_finrank_jwSub hN hinv σ₁.2
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast h1))
      set sc := LinearMap.trace ℂ _ ((jwIsoBasis N inv c σ₁.2 a).adjoint.comp
        (T.comp (jwIsoBasis N inv c' σ₁.2 b))).toLinearMap /
        (Module.finrank ℂ (jwSub N inv σ₁.2) : ℂ)
      have hEq : sc • (jwIsoBasis N inv c σ₁.2 a).comp (jwIsoBasis N inv c' σ₁.2 b).adjoint =
          (sc / ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ₁.2)) : ℝ) : ℂ)) •
            isoSectorOp N inv (K := K) c c' ⟨σ₁, (a, b)⟩ := by
        simp only [isoSectorOp, smul_smul, div_mul_cancel₀ _ hsq_ne]
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨σ₁, (a, b)⟩, rfl⟩)
    · have hM0 : (jwIsoBasis N inv c σ₁.2 a).adjoint.comp
          (T.comp (jwIsoBasis N inv c' σ₂.2 b)) = 0 := by
        calc (jwIsoBasis N inv c σ₁.2 a).adjoint.comp (T.comp (jwIsoBasis N inv c' σ₂.2 b))
            = ((jwProj N inv σ₁.2).comp (jwIsoBasis N inv c σ₁.2 a).adjoint).comp
                ((T.comp (jwIsoBasis N inv c' σ₂.2 b)).comp (jwProj N inv σ₂.2)) := by
              rw [hadj, ContinuousLinearMap.comp_assoc, hb.2]
          _ = (jwProj N inv σ₁.2).comp
                (((jwIsoBasis N inv c σ₁.2 a).adjoint.comp
                  (T.comp (jwIsoBasis N inv c' σ₂.2 b))).comp (jwProj N inv σ₂.2)) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = 0 := by
              rcases σ₁ with ⟨d₁, σ₁⟩; rcases σ₂ with ⟨d₂, σ₂⟩
              by_cases hd : d₁.1 = d₂.1
              · have hd' : d₁ = d₂ := Fin.ext hd
                subst hd'
                have hσne : σ₁ ≠ σ₂ := fun h ↦ hσ (by rw [h])
                exact jwProj_comp_tlHom_comp_jwProj_eq_zero_of_ne N hinv hσne hmemM
              · exact jwProj_comp_tlHom_comp_jwProj_eq_zero_of_len_ne N hinv hd hmemM
      rw [hM0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact Submodule.zero_mem _
  have hmap : bendOp N T ∈ Submodule.span ℂ (Set.range (isoSectorVec N inv (K := K) c c')) := by
    have himg : Set.range (isoSectorVec N inv (K := K) c c') =
        (bendOp N).toLinearMap '' Set.range (isoSectorOp N inv (K := K) c c') :=
      Set.range_comp (bendOp N) (isoSectorOp N inv (K := K) c c')
    rw [himg, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hT_exp
  simpa [T] using hmap

private theorem isoSectorVec_apply_revAppend (N : ℕ) {α : Type*} (inv : α → α) {k ℓ K : ℕ}
    (c : Fin k → α) (c' : Fin ℓ → α) (σ : SectorIdx α K)
    (a : Fin (Module.finrank ℂ (jwHomSpace N inv c σ.2)))
    (b : Fin (Module.finrank ℂ (jwHomSpace N inv c' σ.2)))
    (u : Fin k → Fin N) (u' : Fin ℓ → Fin N) :
    isoSectorVec N inv (K := K) c c' ⟨σ, (a, b)⟩ (revAppend u u') =
      ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ) *
        ∑ m : Fin σ.1.1 → Fin N,
          ⟪EuclideanSpace.single u (1 : ℂ),
            jwIsoBasis N inv c σ.2 a (EuclideanSpace.single m (1 : ℂ))⟫_ℂ *
          star ⟪EuclideanSpace.single u' (1 : ℂ),
            jwIsoBasis N inv c' σ.2 b (EuclideanSpace.single m (1 : ℂ))⟫_ℂ := by
  simp only [isoSectorVec, isoSectorOp, map_smul, PiLp.smul_apply, smul_eq_mul,
    bendOp_apply_revAppend, ContinuousLinearMap.comp_apply]
  congr 1
  conv_lhs =>
    rw [← sum_smul_single_local
      ((jwIsoBasis N inv c' σ.2 b).adjoint (EuclideanSpace.single u' (1 : ℂ))),
      map_sum, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, inner_smul_right, ← inner_single_one_local m,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, mul_comm]
  rfl

private theorem isoSector_sum_factor (N : ℕ) {α : Type*} (inv : α → α) {k ℓ K : ℕ}
    (c : Fin k → α) (c' : Fin ℓ → α) (σ : SectorIdx α K)
    (i j : Fin k → Fin N) (i' j' : Fin ℓ → Fin N) :
    ∑ a, ∑ b,
        star (isoSectorVec N inv (K := K) c c' ⟨σ, (a, b)⟩ (revAppend j j')) *
          isoSectorVec N inv (K := K) c c' ⟨σ, (a, b)⟩ (revAppend i i') =
      (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) *
        ∑ m : Fin σ.1.1 → Fin N, ∑ n : Fin σ.1.1 → Fin N,
          star (∑ a, star ⟪EuclideanSpace.single i (1 : ℂ),
              jwIsoBasis N inv c σ.2 a (EuclideanSpace.single m (1 : ℂ))⟫_ℂ *
            ⟪EuclideanSpace.single j (1 : ℂ),
              jwIsoBasis N inv c σ.2 a (EuclideanSpace.single n (1 : ℂ))⟫_ℂ) *
          (∑ b, star ⟪EuclideanSpace.single i' (1 : ℂ),
              jwIsoBasis N inv c' σ.2 b (EuclideanSpace.single m (1 : ℂ))⟫_ℂ *
            ⟪EuclideanSpace.single j' (1 : ℂ),
              jwIsoBasis N inv c' σ.2 b (EuclideanSpace.single n (1 : ℂ))⟫_ℂ) := by
  let A := fun a m ↦ ⟪EuclideanSpace.single i (1 : ℂ),
    jwIsoBasis N inv c σ.2 a (EuclideanSpace.single m (1 : ℂ))⟫_ℂ
  let B := fun a n ↦ ⟪EuclideanSpace.single j (1 : ℂ),
    jwIsoBasis N inv c σ.2 a (EuclideanSpace.single n (1 : ℂ))⟫_ℂ
  let A' := fun b m ↦ ⟪EuclideanSpace.single i' (1 : ℂ),
    jwIsoBasis N inv c' σ.2 b (EuclideanSpace.single m (1 : ℂ))⟫_ℂ
  let B' := fun b n ↦ ⟪EuclideanSpace.single j' (1 : ℂ),
    jwIsoBasis N inv c' σ.2 b (EuclideanSpace.single n (1 : ℂ))⟫_ℂ
  have hstar_sq : star ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ) =
      ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ) := Complex.conj_ofReal _
  have hterm_ab : ∀ a b,
      star (isoSectorVec N inv (K := K) c c' ⟨σ, (a, b)⟩ (revAppend j j')) *
        isoSectorVec N inv (K := K) c c' ⟨σ, (a, b)⟩ (revAppend i i') =
      (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) *
        ∑ m : Fin σ.1.1 → Fin N, ∑ n : Fin σ.1.1 → Fin N,
          (A a m * star (B a n)) * (star (A' b m) * B' b n) := fun a b ↦ by
    rw [isoSectorVec_apply_revAppend N inv c c' σ a b j j',
      isoSectorVec_apply_revAppend N inv c c' σ a b i i', star_mul, hstar_sq]
    have hreord :
        (star (∑ n, B a n * star (B' b n)) *
            ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ)) *
          (((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ) *
            ∑ m, A a m * star (A' b m)) =
        (((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ) *
          ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ)) *
          ((∑ m, A a m * star (A' b m)) * star (∑ n, B a n * star (B' b n))) := by ring
    change (star (∑ n, B a n * star (B' b n)) *
            ((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ)) *
          (((Real.sqrt (Module.finrank ℂ (jwSub N inv σ.2)) : ℝ) : ℂ) *
            ∑ m, A a m * star (A' b m)) = _
    rw [hreord, sqrt_finrank_jwSub_mul_self]
    congr 1
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul, star_star]
    ring
  simp_rw [hterm_ab, ← Finset.mul_sum]
  congr 1
  simp_rw [star_sum, star_mul, star_star]
  calc ∑ a, ∑ b, ∑ m, ∑ n, (A a m * star (B a n)) * (star (A' b m) * B' b n)
      = ∑ m, ∑ n, ∑ a, ∑ b, (A a m * star (B a n)) * (star (A' b m) * B' b n) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ m, ∑ n, (∑ a, star (B a n) * A a m) * (∑ b, star (A' b m) * B' b n) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Isotypic projection formula: for `N ≥ 2` and `K ≥ max k ℓ`, the matrix entry of the orthogonal
projection onto `invPartSpan N inv (invRevAppend inv c c')` factors as a positive-weight sum of
Hermitian products over all colored Jones–Wenzl sectors of length `≤ K`. -/
theorem starProjection_invPartSpan_matrix_entry {N : ℕ} (hN : 2 ≤ N)
    {α : Type*} [Fintype α] {inv : α → α} (hinv : Function.Involutive inv)
    {k ℓ K : ℕ} (hkK : k ≤ K) (hℓK : ℓ ≤ K)
    (c : Fin k → α) (c' : Fin ℓ → α)
    (i j : Fin k → Fin N) (i' j' : Fin ℓ → Fin N) :
    ⟪EuclideanSpace.single (revAppend i i') (1 : ℂ),
      (invPartSpan N inv (invRevAppend inv c c')).starProjection
        (EuclideanSpace.single (revAppend j j') (1 : ℂ))⟫_ℂ =
    ∑ σ : (Σ d : Fin (K + 1), Fin d.1 → α),
      (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) *
        ∑ m : Fin σ.1.1 → Fin N, ∑ n : Fin σ.1.1 → Fin N,
          star (∑ a, star ⟪EuclideanSpace.single i (1 : ℂ),
              jwIsoBasis N inv c σ.2 a (EuclideanSpace.single m (1 : ℂ))⟫_ℂ *
            ⟪EuclideanSpace.single j (1 : ℂ),
              jwIsoBasis N inv c σ.2 a (EuclideanSpace.single n (1 : ℂ))⟫_ℂ) *
          (∑ b, star ⟪EuclideanSpace.single i' (1 : ℂ),
              jwIsoBasis N inv c' σ.2 b (EuclideanSpace.single m (1 : ℂ))⟫_ℂ *
            ⟪EuclideanSpace.single j' (1 : ℂ),
              jwIsoBasis N inv c' σ.2 b (EuclideanSpace.single n (1 : ℂ))⟫_ℂ) := by
  classical
  rw [starProjection_eq_sum_of_orthonormal_span _ (isoSectorVec N inv (K := K) c c')
      (isoSectorVec_mem N hinv c c') (isoSectorVec_orth hN hinv c c')
      (invPartSpan_le_span_isoSectorVec hN hinv hkK hℓK c c'),
    inner_sum]
  have hterm : ∀ x : IsoIdx N inv K c c',
      ⟪EuclideanSpace.single (revAppend i i') (1 : ℂ),
        ⟪isoSectorVec N inv (K := K) c c' x,
          EuclideanSpace.single (revAppend j j') (1 : ℂ)⟫_ℂ •
          isoSectorVec N inv (K := K) c c' x⟫_ℂ =
      star (isoSectorVec N inv (K := K) c c' x (revAppend j j')) *
        isoSectorVec N inv (K := K) c c' x (revAppend i i') := fun x ↦ by
    rw [inner_smul_right, inner_single_one_local, ← inner_conj_symm, inner_single_one_local]
    rfl
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact isoSector_sum_factor N inv c c' σ i j i' j'

/-! ### Section 2: Weingarten Kernel Positivity -/

/-- Positive semidefiniteness of the colored Temperley–Lieb Weingarten kernel for `N ≥ 2`. -/
theorem weingartenKernel_pos {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    {ι : Type*} (s : Finset ι)
    (len : ι → ℕ) (col : (r : ι) → Fin (len r) → α)
    (leftIdx rightIdx : (r : ι) → Fin (len r) → Fin N)
    (coeff : ι → ℂ) :
    (0 : ℂ) ≤ ∑ r ∈ s, ∑ t ∈ s,
      star (coeff r) * coeff t *
        ⟪EuclideanSpace.single (revAppend (leftIdx r) (leftIdx t)) (1 : ℂ),
          (invPartSpan N inv (invRevAppend inv (col r) (col t))).starProjection
            (EuclideanSpace.single (revAppend (rightIdx r) (rightIdx t)) (1 : ℂ))⟫_ℂ := by
  let _ : Fintype α := Fintype.ofFinite α
  classical
  let K : ℕ := s.sup len
  let G : (σ : Σ d : Fin (K + 1), Fin d.1 → α) →
      (Fin σ.1.1 → Fin N) → (Fin σ.1.1 → Fin N) → ι → ℂ :=
    fun σ m n r ↦
      ∑ a, star ⟪EuclideanSpace.single (leftIdx r) (1 : ℂ),
          jwIsoBasis N inv (col r) σ.2 a (EuclideanSpace.single m (1 : ℂ))⟫_ℂ *
        ⟪EuclideanSpace.single (rightIdx r) (1 : ℂ),
          jwIsoBasis N inv (col r) σ.2 a (EuclideanSpace.single n (1 : ℂ))⟫_ℂ
  have hrewrite :
      ∑ r ∈ s, ∑ t ∈ s,
        star (coeff r) * coeff t *
          ⟪EuclideanSpace.single (revAppend (leftIdx r) (leftIdx t)) (1 : ℂ),
            (invPartSpan N inv (invRevAppend inv (col r) (col t))).starProjection
              (EuclideanSpace.single (revAppend (rightIdx r) (rightIdx t)) (1 : ℂ))⟫_ℂ =
      ∑ σ : (Σ d : Fin (K + 1), Fin d.1 → α),
        (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) *
          ∑ m : Fin σ.1.1 → Fin N, ∑ n : Fin σ.1.1 → Fin N,
            star (∑ r ∈ s, coeff r * G σ m n r) * (∑ t ∈ s, coeff t * G σ m n t) := by
    have hstep :
        ∑ r ∈ s, ∑ t ∈ s,
          star (coeff r) * coeff t *
            ⟪EuclideanSpace.single (revAppend (leftIdx r) (leftIdx t)) (1 : ℂ),
              (invPartSpan N inv (invRevAppend inv (col r) (col t))).starProjection
                (EuclideanSpace.single (revAppend (rightIdx r) (rightIdx t)) (1 : ℂ))⟫_ℂ =
        ∑ r ∈ s, ∑ t ∈ s,
          ∑ σ : (Σ d : Fin (K + 1), Fin d.1 → α),
            (Module.finrank ℂ (jwSub N inv σ.2) : ℂ) *
              ∑ m : Fin σ.1.1 → Fin N, ∑ n : Fin σ.1.1 → Fin N,
                star (coeff r * G σ m n r) * (coeff t * G σ m n t) := by
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun t ht ↦ ?_
      rw [starProjection_invPartSpan_matrix_entry hN hinv
        (Finset.le_sup (f := len) hr) (Finset.le_sup (f := len) ht), Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change star (coeff r) * coeff t * (star (G σ m n r) * G σ m n t) = _
      rw [star_mul]
      ring
    rw [hstep]
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hrewrite]
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ ?_
  exact star_mul_self_nonneg (∑ r ∈ s, coeff r * G σ m n r)

end PaperLib.CStarAlgebra
