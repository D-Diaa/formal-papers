module

public import PaperLib.Topology.SurfaceMappingClass.CuffApprox

import PaperLib.Topology.SurfaceMappingClass.EquivariantIsotopy
import PaperLib.Topology.SurfaceMappingClass.KleinBigon

/-!
# Multi-Cuff Straightening on Closed Hyperbolic Surfaces

This module extends the single-cuff straightening theorem
`TauCeti.UpperHalfPlane.exists_equivariant_isotopy_fixing_geodesicLine` (from `CuffApprox`) by
induction over any finite uniformly separated family of hyperbolic cuffs on `Γ \ ℍ`:

- `TauCeti.UpperHalfPlane.isClosed_cuffPrefix`: proves closedness of the `Γ`-invariant union of
  the first `m` cuff axis families directly from the uniform separation distance `δ > 0`.
- `TauCeti.UpperHalfPlane.exists_equivariant_isotopy_fixing_cuffSystem`: isotopes any
  `Γ`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ` through a `Γ`-equivariant ambient isotopy `Φ` so that
  `Φ.finalHomeomorph (f z) = z` pointwise on every `Γ`-translate of every cuff axis in the family.
-/

public section

noncomputable section

open Metric Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

private lemma range_geodesicLine_eq_of_zpowers {Γ : Subgroup PSL(2, ℝ)}
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {γ₁ γ₂ : Γ} (hmem : γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers g₀) :
    Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * h₀)) =
      Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * h₀)) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hγ₂ : γ₂ = γ₁ * g₀ ^ n := by
    rw [hn, mul_inv_cancel_left]
  rw [← smul_geodesicLine_range, ← smul_geodesicLine_range, hγ₂, Subgroup.coe_mul, mul_smul]
  have hfix : ((g₀ ^ n : Γ) : PSL(2, ℝ)) • Set.range (geodesicLine h₀) =
      Set.range (geodesicLine h₀) := by
    simpa [Subgroup.smul_def] using zpow_smul_range_geodesicLine hg₀ n
  rw [hfix]

/-- Closedness of the `Γ`-invariant union of the first `m` cuff axis families in a uniformly
separated hyperbolic cuff system. -/
theorem isClosed_cuffPrefix
    {Γ : Subgroup PSL(2, ℝ)} {N : ℕ}
    (h : Fin N → PSL(2, ℝ)) (τ : Fin N → ℝ) (g : Fin N → Γ)
    (hg : ∀ k, (g k : PSL(2, ℝ)) = h k * ↑(dilation (τ k)) * (h k)⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ (k₁ k₂ : Fin N) (γ₁ γ₂ : Γ),
      ¬ (k₁ = k₂ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (g k₁)) →
      ∀ x ∈ Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * h k₁)),
      ∀ y ∈ Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * h k₂)),
        δ ≤ dist x y)
    (m : ℕ) :
    IsClosed (⋃ (k : Fin N) (_ : k.1 < m) (γ : Γ),
      Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h k))) := by
  set M : Set ℍ := ⋃ (k : Fin N) (_ : k.1 < m) (γ : Γ),
    Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h k))
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨y₁, hy₁M, hxy₁⟩ := Metric.mem_closure_iff.mp hx (δ / 2) (half_pos hδ)
  simp only [M, mem_iUnion] at hy₁M
  obtain ⟨k₁, hk₁, γ₁, hy₁L⟩ := hy₁M
  set L₁ : Set ℍ := Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * h k₁))
  have hsub : M ∩ ball x (δ / 2) ⊆ L₁ := by
    rintro y₂ ⟨hy₂M, hy₂B⟩
    simp only [M, mem_iUnion] at hy₂M
    obtain ⟨k₂, -, γ₂, hy₂L⟩ := hy₂M
    have hlt : dist y₁ y₂ < δ := by
      have htri := dist_triangle y₁ x y₂
      rw [dist_comm y₁ x, dist_comm x y₂] at htri
      linarith [mem_ball.mp hy₂B]
    have hrel : k₁ = k₂ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (g k₁) := by
      by_contra hnot
      exact not_le_of_gt hlt (hsep k₁ k₂ γ₁ γ₂ hnot y₁ hy₁L y₂ hy₂L)
    rcases hrel with ⟨rfl, hmem⟩
    rwa [range_geodesicLine_eq_of_zpowers (hg k₁) hmem] at hy₂L
  have hx_cl : x ∈ closure L₁ := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨y, hyM, hxy⟩ := Metric.mem_closure_iff.mp hx (min ε (δ / 2)) (lt_min hε (half_pos hδ))
    refine ⟨y, hsub ⟨hyM, ?_⟩, lt_of_lt_of_le hxy (min_le_left _ _)⟩
    rw [mem_ball, dist_comm]
    exact lt_of_lt_of_le hxy (min_le_right _ _)
  have hL₁_cl : IsClosed L₁ := (isometry_geodesicLine _).isClosedEmbedding.isClosed_range
  rw [hL₁_cl.closure_eq] at hx_cl
  exact mem_iUnion.mpr ⟨k₁, mem_iUnion.mpr ⟨hk₁, mem_iUnion.mpr ⟨γ₁, hx_cl⟩⟩⟩

/-- **Multi-Cuff Straightening Theorem**: given a discrete cocompact torsion-free subgroup
`Γ ≤ PSL(2, ℝ)`, a finite family of `N` hyperbolic cuffs `g k = h k * dilation (τ k) * (h k)⁻¹`
(`0 < τ k`) whose distinct `Γ`-orbit translates are uniformly separated by `δ > 0`, and any
`Γ`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ`, there exists a `Γ`-equivariant ambient isotopy
`Φ : TauCeti.AmbientIsotopy ℍ` such that `Φ.finalHomeomorph (f z) = z` for every `k : Fin N`,
every `γ : Γ`, and every `z ∈ Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h k))`. -/
theorem exists_equivariant_isotopy_fixing_cuffSystem
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {N : ℕ} (h : Fin N → PSL(2, ℝ)) (τ : Fin N → ℝ) (hτ : ∀ k, 0 < τ k)
    (g : Fin N → Γ)
    (hg : ∀ k, (g k : PSL(2, ℝ)) = h k * ↑(dilation (τ k)) * (h k)⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ (k₁ k₂ : Fin N) (γ₁ γ₂ : Γ),
      ¬ (k₁ = k₂ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (g k₁)) →
      ∀ x ∈ Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * h k₁)),
      ∀ y ∈ Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * h k₂)),
        δ ≤ dist x y)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy Γ Φ ∧
      ∀ (k : Fin N) (γ : Γ),
        ∀ z ∈ Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h k)),
          Φ.finalHomeomorph (f z) = z := by
  let M : ℕ → Set ℍ := fun m ↦
    ⋃ (k : Fin N) (_ : k.1 < m) (γ : Γ), Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h k))
  have hM_inv : ∀ (m : ℕ) (γ : Γ) (z : ℍ), z ∈ M m → γ • z ∈ M m := by
    intro m γ z hz
    simp only [M, mem_iUnion] at hz ⊢
    obtain ⟨k, hk, γ₁, hzL⟩ := hz
    refine ⟨k, hk, γ * γ₁, ?_⟩
    rw [Subgroup.coe_mul, mul_assoc, ← smul_geodesicLine_range]
    exact ⟨z, hzL, rfl⟩
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ Φ : TauCeti.AmbientIsotopy ℍ,
        IsEquivariantAmbientIsotopy Γ Φ ∧
        ∀ z ∈ M m, Φ.finalHomeomorph (f z) = z := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨TauCeti.AmbientIsotopy.refl ℍ, isEquivariantAmbientIsotopy_refl Γ, fun z hz ↦ ?_⟩
      simp only [M, mem_iUnion] at hz
      obtain ⟨_, hk, -⟩ := hz
      exact (Nat.not_lt_zero _ hk).elim
    | succ m ih =>
      intro hm
      obtain ⟨Φ_m, hΦ_m_eq, hΦ_m_fix⟩ := ih (Nat.le_of_succ_le hm)
      set k₀ : Fin N := ⟨m, hm⟩
      let f_m : ℍ ≃ₜ ℍ := f.trans Φ_m.finalHomeomorph
      have hf_m_eq : ∀ (γ : Γ) (z : ℍ), f_m (γ • z) = γ • f_m z := fun γ z ↦ by
        change Φ_m.finalHomeomorph (f (γ • z)) = γ • Φ_m.finalHomeomorph (f z)
        rw [hf_eq, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply,
          (isEquivariantAmbientIsotopy_def Γ Φ_m).mp hΦ_m_eq 1 γ (f z),
          ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
      have hf_m_fix : ∀ z ∈ M m, f_m z = z := fun z hz ↦ hΦ_m_fix z hz
      have hsep_k₀ : ∀ γ : Γ, γ ∉ Subgroup.zpowers (g k₀) →
          ∀ x ∈ Set.range (geodesicLine (h k₀)),
          ∀ y ∈ γ • Set.range (geodesicLine (h k₀)), δ ≤ dist x y := fun γ hγ x hx y hy ↦ by
        have hx' : x ∈ Set.range (geodesicLine (((1 : Γ) : PSL(2, ℝ)) * h k₀)) := by
          simpa using hx
        have hy' : y ∈ Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h k₀)) := by
          rwa [← smul_geodesicLine_range]
        exact hsep k₀ k₀ 1 γ (fun ⟨_, hmem⟩ ↦ hγ (by simpa using hmem)) x hx' y hy'
      have hM_geod : ∀ z ∈ M m, ∃ m' : PSL(2, ℝ), z ∈ Set.range (geodesicLine m') ∧
          Set.range (geodesicLine m') ⊆ M m ∧
          Disjoint (Set.range (geodesicLine m')) (Set.range (geodesicLine (h k₀))) := by
        intro z hz
        simp only [M, mem_iUnion] at hz
        obtain ⟨k, hk, γ, hzL⟩ := hz
        refine ⟨(γ : PSL(2, ℝ)) * h k, hzL, fun y hy ↦
            mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, mem_iUnion.mpr ⟨γ, hy⟩⟩⟩,
          Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
        have hw₂' : w ∈ Set.range (geodesicLine (((1 : Γ) : PSL(2, ℝ)) * h k₀)) := by
          simpa using hw₂
        have hnot : ¬ (k = k₀ ∧ γ⁻¹ * 1 ∈ Subgroup.zpowers (g k)) := fun ⟨hk_eq, _⟩ ↦ by
          have : k.1 = m := congrArg Fin.val hk_eq
          omega
        have hle := hsep k k₀ γ 1 hnot w hw₁ w hw₂'
        rw [dist_self] at hle
        linarith
      obtain ⟨Ψ, hΨ_eq, hΨ_M, hΨ_fix⟩ := exists_equivariant_isotopy_fixing_geodesicLine
        (hτ k₀) (hg k₀) hδ hsep_k₀ (isClosed_cuffPrefix h τ g hg hδ hsep m) (hM_inv m) hM_geod
        f_m hf_m_eq hf_m_fix
      refine ⟨Φ_m.trans Ψ, hΦ_m_eq.trans hΨ_eq, fun z hz ↦ ?_⟩
      simp only [M, mem_iUnion] at hz
      obtain ⟨k, hk, γ, hzL⟩ := hz
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
      · have hzM : z ∈ M m := mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨γ, hzL⟩⟩⟩
        rw [hΦ_m_fix z hzM, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply, hΨ_M 1 z hzM]
      · have hkk₀ : k = k₀ := Fin.ext heq
        subst hkk₀
        rw [← smul_geodesicLine_range] at hzL
        obtain ⟨w, hwL, hwz⟩ := hzL
        dsimp only at hwz
        change Ψ.finalHomeomorph (f_m z) = z
        rw [← hwz, ← Subgroup.smul_def, hf_m_eq,
          TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          (isEquivariantAmbientIsotopy_def Γ Ψ).mp hΨ_eq 1 γ (f_m w),
          ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          hΨ_fix w hwL]
  obtain ⟨Φ, hΦ_eq, hΦ_fix⟩ := hind N le_rfl
  exact ⟨Φ, hΦ_eq, fun k γ z hz ↦
    hΦ_fix z (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨k.2, mem_iUnion.mpr ⟨γ, hz⟩⟩⟩)⟩

end TauCeti.UpperHalfPlane

end
