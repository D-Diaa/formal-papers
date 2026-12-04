module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarBracket
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt

/-!
# Global Smooth $\mathrm{b}$-Poisson Bracket on the $\mathrm{b}$-Cosphere Bundle

Glues the interior symplectic bracket `intBracket` and boundary-smooth collar bracket `colBracket`
into the global smooth homogeneous degree-$(m_1, m_2)$ $\mathrm{b}$-Poisson bracket
`bPoissonBracket` on `UnitTangentBundle n X`, and establishes its algebraic laws and generator
identities for smooth multipliers and $\mathrm{b}$-vector fields.

## Main declarations

- `Microlocal.bPoissonBracket`: global smooth $\mathrm{b}$-Poisson bracket
  $C^\infty({}^{\mathrm{b}}S^* X; \mathbb{C}) \times C^\infty({}^{\mathrm{b}}S^* X; \mathbb{C})
  \to C^\infty({}^{\mathrm{b}}S^* X; \mathbb{C})$ of homogeneous degrees $(m_1, m_2)$.
- `Microlocal.bPoissonBracket_zero_left`, `Microlocal.bPoissonBracket_zero_right`,
  `Microlocal.bPoissonBracket_add_left`, `Microlocal.bPoissonBracket_add_right`,
  `Microlocal.bPoissonBracket_smul_left`, `Microlocal.bPoissonBracket_smul_right`,
  `Microlocal.bPoissonBracket_skew`, `Microlocal.bPoissonBracket_mul_left`,
  `Microlocal.bPoissonBracket_mul_right`: bilinearity, skew-symmetry, and graded Leibniz laws.
- `Microlocal.bPoissonBracket_pullback_pullback`,
  `Microlocal.bPoissonBracket_bVectorFieldSymbol_pullback`,
  `Microlocal.bPoissonBracket_bVectorFieldSymbol_bVectorFieldSymbol`: generator bracket identities
  for smooth multipliers and $\mathrm{b}$-vector fields.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: global $\mathrm{b}$-Poisson
  bracket and principal-symbol commutator laws for `Microlocal.melrose_bCalculus_exists`.
-/

public section

open scoped ContDiff Manifold InnerProductSpace
open Set Filter Topology Bundle

noncomputable section

namespace Microlocal

universe u


/-! ### Section 3: Global Smooth $\mathrm{b}$-Poisson Bracket and Algebraic Laws -/

section GlobalBracket

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Underlying function of the global $\mathrm{b}$-Poisson bracket on `UnitTangentBundle n X`. -/
private def bPoissonBracketFun (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    (q : UnitTangentBundle n X) : ℂ :=
  @dite _ (0 < ρ q.proj) (Classical.propDecidable _)
    (fun _ ↦ intBracket c q.proj m₁ m₂ f g q)
    (fun hpos ↦
      have hcol : q.proj ∈ c.collarOpens := by
        change q.proj ∈ (c.collarOpens : Set X)
        rw [c.collarOpens_eq]
        have h0 : ρ q.proj = 0 := le_antisymm (not_lt.mp hpos) (hρ.nonneg q.proj)
        change ρ q.proj < c.eps
        rw [h0]
        exact c.eps_pos
      colBracket c (c.toDiffeomorph ⟨q.proj, hcol⟩).1 m₁ m₂ f g q)

private lemma bPoissonBracketFun_eq_intBracket (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₀ : X) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q : UnitTangentBundle n X}
    (hsrc : q.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hpos : 0 < ρ q.proj) :
    bPoissonBracketFun c hρ m₁ m₂ f g q = intBracket c x₀ m₁ m₂ f g q := by
  dsimp only [bPoissonBracketFun]
  rw [dite_eq_left hpos]
  exact intBracket_indep c hρ q.proj x₀ m₁ m₂ f g (mem_extChartAt_source q.proj) hsrc hpos

omit [T2Space X] in
private lemma dense_proj_rho_pos (hρ : IsSmoothBoundaryDefFun ρ) :
    Dense {q : UnitTangentBundle n X | 0 < ρ q.proj} := by
  have hEq : {q : UnitTangentBundle n X | 0 < ρ q.proj} =
      UnitTangentBundle.baseProj ⁻¹' ((𝓡∂ (n + 1)).boundary X)ᶜ := by
    ext q
    exact (hρ.pos_iff_isInteriorPoint q.proj).trans
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _)
  rw [hEq]
  exact UnitTangentBundle.dense_baseProj_preimage_interior (n := n) (X := X)

omit [T2Space X] in
private lemma colBracket_indep (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (b₁ b₂ : ↥((𝓡∂ (n + 1)).boundary X)) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q : UnitTangentBundle n X} (hq : q.proj ∈ c.collarOpens)
    (hsrc₁ : (c.toDiffeomorph ⟨q.proj, hq⟩).1 ∈ (extChartAt (𝓡 n) b₁).source)
    (hsrc₂ : (c.toDiffeomorph ⟨q.proj, hq⟩).1 ∈ (extChartAt (𝓡 n) b₂).source) :
    colBracket c b₁ m₁ m₂ f g q = colBracket c b₂ m₁ m₂ f g q := by
  let U : Set (UnitTangentBundle n X) :=
    UnitTangentBundle.proj ⁻¹' (colChartSet c b₁ ∩ colChartSet c b₂)
  have hU_open : IsOpen U :=
    ((isOpen_colChartSet c b₁).inter (isOpen_colChartSet c b₂)).preimage
      UnitTangentBundle.continuous_proj
  have hqU : q ∈ U :=
    ⟨(mem_colChartSet_iff c b₁ q.proj).mpr ⟨hq, hsrc₁⟩,
      (mem_colChartSet_iff c b₂ q.proj).mpr ⟨hq, hsrc₂⟩⟩
  let D : Set (UnitTangentBundle n X) := {r : UnitTangentBundle n X | 0 < ρ r.proj}
  have hmem_cl : q ∈ closure (U ∩ D) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hVU : V ∩ U ∈ 𝓝 q := Filter.inter_mem hV (hU_open.mem_nhds hqU)
    obtain ⟨W, hW_sub, hW_open, hqW⟩ := mem_nhds_iff.mp hVU
    obtain ⟨r, hrW, hrD⟩ := (dense_proj_rho_pos hρ).inter_open_nonempty W hW_open ⟨q, hqW⟩
    exact ⟨r, (hW_sub hrW).1, (hW_sub hrW).2, hrD⟩
  have hcont₁ : ContinuousAt (colBracket c b₁ m₁ m₂ f g) q :=
    (contMDiffAt_colBracket c b₁ m₁ m₂ f g hq hsrc₁).continuousAt
  have hcont₂ : ContinuousAt (colBracket c b₂ m₁ m₂ f g) q :=
    (contMDiffAt_colBracket c b₂ m₁ m₂ f g hq hsrc₂).continuousAt
  have heqOn : EqOn (colBracket c b₁ m₁ m₂ f g) (colBracket c b₂ m₁ m₂ f g) (U ∩ D) := by
    rintro r ⟨⟨hr1_mem, hr2_mem⟩, hrpos⟩
    obtain ⟨hr1, hb1⟩ := (mem_colChartSet_iff c b₁ r.proj).mp hr1_mem
    obtain ⟨hr2, hb2⟩ := (mem_colChartSet_iff c b₂ r.proj).mp hr2_mem
    have h1 := colBracket_eq_intBracket c hρ b₁ r.proj m₁ m₂ f g hr1 hb1
      (mem_extChartAt_source r.proj) hrpos
    have h2 := colBracket_eq_intBracket c hρ b₂ r.proj m₁ m₂ f g hr2 hb2
      (mem_extChartAt_source r.proj) hrpos
    exact h1.trans h2.symm
  have h1_lim : Tendsto (colBracket c b₁ m₁ m₂ f g) (𝓝[U ∩ D] q)
      (𝓝 (colBracket c b₁ m₁ m₂ f g q)) := hcont₁.continuousWithinAt
  have h2_lim : Tendsto (colBracket c b₁ m₁ m₂ f g) (𝓝[U ∩ D] q)
      (𝓝 (colBracket c b₂ m₁ m₂ f g q)) :=
    hcont₂.continuousWithinAt.congr' (eventually_nhdsWithin_of_forall fun _ hr ↦ (heqOn hr).symm)
  let _ : NeBot (𝓝[U ∩ D] q) := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  exact tendsto_nhds_unique h1_lim h2_lim

omit [T2Space X] in
private lemma bPoissonBracketFun_eq_colBracket (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q : UnitTangentBundle n X} (hq : q.proj ∈ c.collarOpens)
    (hsrc : (c.toDiffeomorph ⟨q.proj, hq⟩).1 ∈ (extChartAt (𝓡 n) b₀).source) :
    bPoissonBracketFun c hρ m₁ m₂ f g q = colBracket c b₀ m₁ m₂ f g q := by
  dsimp only [bPoissonBracketFun]
  by_cases hpos : 0 < ρ q.proj
  · rw [dite_eq_left hpos]
    exact (colBracket_eq_intBracket c hρ b₀ q.proj m₁ m₂ f g hq hsrc
      (mem_extChartAt_source q.proj) hpos).symm
  · rw [dite_eq_right hpos]
    exact colBracket_indep c hρ _ b₀ m₁ m₂ f g hq (mem_extChartAt_source _) hsrc

private lemma contMDiff_bPoissonBracketFun (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (m₁ m₂ : ℝ) (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiff (𝓡∂ (2 * n + 1)) 𝓘(ℝ, ℂ) ∞ (bPoissonBracketFun c hρ m₁ m₂ f g) := by
  intro q₀
  by_cases hpos : 0 < ρ q₀.proj
  · have hint := contMDiffAt_intBracket c hρ q₀.proj m₁ m₂ f g (mem_extChartAt_source q₀.proj) hpos
    refine hint.congr_of_eventuallyEq ?_
    have hsrc_open : IsOpen (extChartAt (𝓡∂ (n + 1)) q₀.proj).source := by
      rw [extChartAt_source]
      exact (chartAt (EuclideanHalfSpace (n + 1)) q₀.proj).open_source
    have hpos_open : IsOpen {x : X | 0 < ρ x} :=
      isOpen_lt continuous_const ρ.contMDiff.continuous
    have hnhds : UnitTangentBundle.proj ⁻¹'
        ((extChartAt (𝓡∂ (n + 1)) q₀.proj).source ∩ {x : X | 0 < ρ x}) ∈ 𝓝 q₀ :=
      UnitTangentBundle.continuous_proj.continuousAt.preimage_mem_nhds
        ((hsrc_open.inter hpos_open).mem_nhds ⟨mem_extChartAt_source q₀.proj, hpos⟩)
    filter_upwards [hnhds] with q ⟨hqsrc, hqpos⟩
    exact bPoissonBracketFun_eq_intBracket c hρ q₀.proj m₁ m₂ f g hqsrc hqpos
  · have hcol : q₀.proj ∈ c.collarOpens := by
      change q₀.proj ∈ (c.collarOpens : Set X)
      rw [c.collarOpens_eq]
      have h0 : ρ q₀.proj = 0 := le_antisymm (not_lt.mp hpos) (hρ.nonneg q₀.proj)
      change ρ q₀.proj < c.eps
      rw [h0]
      exact c.eps_pos
    let b₀ := (c.toDiffeomorph ⟨q₀.proj, hcol⟩).1
    have hcb := contMDiffAt_colBracket c b₀ m₁ m₂ f g hcol (mem_extChartAt_source b₀)
    refine hcb.congr_of_eventuallyEq ?_
    have hnhds : UnitTangentBundle.proj ⁻¹' colChartSet c b₀ ∈ 𝓝 q₀ :=
      UnitTangentBundle.continuous_proj.continuousAt.preimage_mem_nhds
        ((isOpen_colChartSet c b₀).mem_nhds
          ((mem_colChartSet_iff c b₀ q₀.proj).mpr ⟨hcol, mem_extChartAt_source b₀⟩))
    filter_upwards [hnhds] with q hqmem
    obtain ⟨hqcol, hqsrc⟩ := (mem_colChartSet_iff c b₀ q.proj).mp hqmem
    exact bPoissonBracketFun_eq_colBracket c hρ b₀ m₁ m₂ f g hqcol hqsrc

/-- Global smooth homogeneous degree-$(m_1, m_2)$ $\mathrm{b}$-Poisson bracket on
`UnitTangentBundle n X`. -/
def bPoissonBracket (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨bPoissonBracketFun c hρ m₁ m₂ f g, contMDiff_bPoissonBracketFun c hρ m₁ m₂ f g⟩

lemma bPoissonBracket_eq_intBracket (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (x₀ : X) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q : UnitTangentBundle n X}
    (hsrc : q.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hpos : 0 < ρ q.proj) :
    bPoissonBracket c hρ m₁ m₂ f g q = intBracket c x₀ m₁ m₂ f g q :=
  bPoissonBracketFun_eq_intBracket c hρ x₀ m₁ m₂ f g hsrc hpos

omit [T2Space X] in
private lemma eq_of_eq_on_interior (hρ : IsSmoothBoundaryDefFun ρ)
    {F G : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : ∀ q : UnitTangentBundle n X, 0 < ρ q.proj → F q = G q) :
    F = G := by
  ext q
  exact congrFun (Continuous.ext_on (dense_proj_rho_pos hρ) F.contMDiff.continuous
    G.contMDiff.continuous fun r hr ↦ h r hr) q

private lemma intBracket_differentiableAt (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (m : ℝ) (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q : UnitTangentBundle n X} (hpos : 0 < ρ q.proj) :
    DifferentiableAt ℝ (UnitTangentBundle.homogExt m f ∘ intLift c q.proj)
      (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q) := by
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) q.proj
  have hz : extChartAt (𝓡∂ (n + 1)) q.proj q.proj ∈ (extChartAt (𝓡∂ (n + 1)) q.proj).target :=
    (extChartAt (𝓡∂ (n + 1)) q.proj).map_source hsrc
  have hposz : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) q.proj).symm
      (extChartAt (𝓡∂ (n + 1)) q.proj q.proj)) := by
    rwa [(extChartAt (𝓡∂ (n + 1)) q.proj).left_inv hsrc]
  have hξ : intCovector c q.proj q ≠ 0 := by
    refine covector_ne_zero_of_lift_eq (intLift_intCovector c q.proj hsrc hpos) ?_
    change (intLift c q.proj (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, 0)).2 =
      (0 : TangentSpace (𝓡∂ (n + 1)) ((extChartAt (𝓡∂ (n + 1)) q.proj).symm
        (extChartAt (𝓡∂ (n + 1)) q.proj q.proj)))
    apply ext_inner_right ℝ
    intro u
    rw [intLift_inner c q.proj hz u, inner_zero_left]
    exact (inner_zero_left _).symm
  exact (contDiffAt_homogExt_comp_intLift c hρ q.proj m f hz hposz hξ).differentiableAt (by simp)

@[simp] lemma bPoissonBracket_zero_left (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (m₁ m₂ : ℝ) (g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ m₂ 0 g = 0 := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ 0 g (mem_extChartAt_source q.proj) hpos]
  change eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ (0 : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X;
        𝓘(ℝ, ℂ), ℂ⟯) ∘ intLift c q.proj)
      (UnitTangentBundle.homogExt m₂ g ∘ intLift c q.proj)
      (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q) = 0
  have h0 : (UnitTangentBundle.homogExt m₁ (0 : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X;
      𝓘(ℝ, ℂ), ℂ⟯) ∘ intLift c q.proj) = (0 : Euc n × Euc n → ℂ) := by
    funext p
    change ((‖(intLift c q.proj p).2‖ ^ m₁ : ℝ) : ℂ) * (0 : ℂ) = 0
    ring
  rw [h0, eucPoissonBracket_zero_left]

@[simp] lemma bPoissonBracket_zero_right (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (m₁ m₂ : ℝ) (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ m₂ f 0 = 0 := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ f 0 (mem_extChartAt_source q.proj) hpos]
  change eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ f ∘ intLift c q.proj)
      (UnitTangentBundle.homogExt m₂ (0 : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X;
        𝓘(ℝ, ℂ), ℂ⟯) ∘ intLift c q.proj)
      (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q) = 0
  have h0 : (UnitTangentBundle.homogExt m₂ (0 : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X;
      𝓘(ℝ, ℂ), ℂ⟯) ∘ intLift c q.proj) = (0 : Euc n × Euc n → ℂ) := by
    funext p
    change ((‖(intLift c q.proj p).2‖ ^ m₂ : ℝ) : ℂ) * (0 : ℂ) = 0
    ring
  rw [h0, eucPoissonBracket_zero_right]

lemma bPoissonBracket_skew (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ m₂ f g = -bPoissonBracket c hρ m₂ m₁ g f := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ f g (mem_extChartAt_source q.proj) hpos]
  change intBracket c q.proj m₁ m₂ f g q = -bPoissonBracket c hρ m₂ m₁ g f q
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₂ m₁ g f (mem_extChartAt_source q.proj) hpos]
  exact eucPoissonBracket_skew _ _ _

lemma bPoissonBracket_add_left (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ : ℝ)
    (f₁ f₂ g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ m₂ (f₁ + f₂) g =
      bPoissonBracket c hρ m₁ m₂ f₁ g + bPoissonBracket c hρ m₁ m₂ f₂ g := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ (f₁ + f₂) g
      (mem_extChartAt_source q.proj) hpos]
  change intBracket c q.proj m₁ m₂ (f₁ + f₂) g q =
    bPoissonBracket c hρ m₁ m₂ f₁ g q + bPoissonBracket c hρ m₁ m₂ f₂ g q
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ f₁ g (mem_extChartAt_source q.proj) hpos,
    bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ f₂ g (mem_extChartAt_source q.proj) hpos]
  have hadd : (UnitTangentBundle.homogExt m₁ (f₁ + f₂) ∘ intLift c q.proj) =
      fun p ↦ (UnitTangentBundle.homogExt m₁ f₁ ∘ intLift c q.proj) p +
        (UnitTangentBundle.homogExt m₁ f₂ ∘ intLift c q.proj) p := by
    funext p
    change ((‖(intLift c q.proj p).2‖ ^ m₁ : ℝ) : ℂ) *
        (f₁ (UnitTangentBundle.normalizeTangent (intLift c q.proj p)) +
          f₂ (UnitTangentBundle.normalizeTangent (intLift c q.proj p))) =
      ((‖(intLift c q.proj p).2‖ ^ m₁ : ℝ) : ℂ) *
        f₁ (UnitTangentBundle.normalizeTangent (intLift c q.proj p)) +
      ((‖(intLift c q.proj p).2‖ ^ m₁ : ℝ) : ℂ) *
        f₂ (UnitTangentBundle.normalizeTangent (intLift c q.proj p))
    ring
  change eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ (f₁ + f₂) ∘ intLift c q.proj)
      (UnitTangentBundle.homogExt m₂ g ∘ intLift c q.proj)
      (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q) = _
  rw [hadd]
  exact eucPoissonBracket_add_left
    (intBracket_differentiableAt c hρ m₁ f₁ hpos) (intBracket_differentiableAt c hρ m₁ f₂ hpos)

lemma bPoissonBracket_add_right (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ : ℝ)
    (f g₁ g₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ m₂ f (g₁ + g₂) =
      bPoissonBracket c hρ m₁ m₂ f g₁ + bPoissonBracket c hρ m₁ m₂ f g₂ := by
  rw [bPoissonBracket_skew, bPoissonBracket_add_left, neg_add,
    ← bPoissonBracket_skew, ← bPoissonBracket_skew]

lemma bPoissonBracket_smul_left (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ : ℝ)
    (a : ℂ) (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ m₂ (a • f) g = a • bPoissonBracket c hρ m₁ m₂ f g := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ (a • f) g (mem_extChartAt_source q.proj) hpos,
    ContMDiffMap.complex_smul_apply,
    bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₂ f g (mem_extChartAt_source q.proj) hpos]
  have hsm : (UnitTangentBundle.homogExt m₁ (a • f) ∘ intLift c q.proj) =
      fun p ↦ a * (UnitTangentBundle.homogExt m₁ f ∘ intLift c q.proj) p := by
    funext p
    change ((‖(intLift c q.proj p).2‖ ^ m₁ : ℝ) : ℂ) *
        ((a • f) (UnitTangentBundle.normalizeTangent (intLift c q.proj p))) =
      a * (((‖(intLift c q.proj p).2‖ ^ m₁ : ℝ) : ℂ) *
        f (UnitTangentBundle.normalizeTangent (intLift c q.proj p)))
    rw [ContMDiffMap.complex_smul_apply]
    ring
  change eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ (a • f) ∘ intLift c q.proj)
      (UnitTangentBundle.homogExt m₂ g ∘ intLift c q.proj)
      (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q) = _
  rw [hsm]
  exact eucPoissonBracket_smul_left a (intBracket_differentiableAt c hρ m₁ f hpos)

lemma bPoissonBracket_smul_right (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ : ℝ)
    (a : ℂ) (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ m₂ f (a • g) = a • bPoissonBracket c hρ m₁ m₂ f g := by
  rw [bPoissonBracket_skew, bPoissonBracket_smul_left, ← smul_neg, ← bPoissonBracket_skew]

lemma bPoissonBracket_mul_left (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ m₃ : ℝ)
    (f₁ f₂ g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ (m₁ + m₂) m₃ (f₁ * f₂) g =
      f₁ * bPoissonBracket c hρ m₂ m₃ f₂ g + f₂ * bPoissonBracket c hρ m₁ m₃ f₁ g := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) q.proj
  rw [bPoissonBracket_eq_intBracket c hρ q.proj (m₁ + m₂) m₃ (f₁ * f₂) g hsrc hpos]
  change intBracket c q.proj (m₁ + m₂) m₃ (f₁ * f₂) g q =
    f₁ q * bPoissonBracket c hρ m₂ m₃ f₂ g q + f₂ q * bPoissonBracket c hρ m₁ m₃ f₁ g q
  rw [bPoissonBracket_eq_intBracket c hρ q.proj m₂ m₃ f₂ g hsrc hpos,
    bPoissonBracket_eq_intBracket c hρ q.proj m₁ m₃ f₁ g hsrc hpos]
  have hmul : ∀ᶠ p in 𝓝 (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q),
      (UnitTangentBundle.homogExt (m₁ + m₂) (f₁ * f₂) ∘ intLift c q.proj) p =
        (UnitTangentBundle.homogExt m₁ f₁ ∘ intLift c q.proj) p *
          (UnitTangentBundle.homogExt m₂ f₂ ∘ intLift c q.proj) p := by
    have hz : extChartAt (𝓡∂ (n + 1)) q.proj q.proj ∈ (extChartAt (𝓡∂ (n + 1)) q.proj).target :=
      (extChartAt (𝓡∂ (n + 1)) q.proj).map_source hsrc
    have hposz : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) q.proj).symm
        (extChartAt (𝓡∂ (n + 1)) q.proj q.proj)) := by
      rwa [(extChartAt (𝓡∂ (n + 1)) q.proj).left_inv hsrc]
    have hlift_cont :=
      (contMDiffAt_intLift c hρ q.proj
        (p₀ := (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q))
        hz hposz).continuousAt
    have hne : (intLift c q.proj
        (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q)).2 ≠ 0 := by
      rw [intLift_intCovector c q.proj hsrc hpos]
      exact norm_ne_zero_iff.mp (by rw [q.norm_eq_one]; exact one_ne_zero)
    filter_upwards [hlift_cont.preimage_mem_nhds (tangent_ne_zero_mem_nhds hne)] with p hpne
    change ((‖(intLift c q.proj p).2‖ ^ (m₁ + m₂) : ℝ) : ℂ) *
        (f₁ (UnitTangentBundle.normalizeTangent (intLift c q.proj p)) *
          f₂ (UnitTangentBundle.normalizeTangent (intLift c q.proj p))) =
      (((‖(intLift c q.proj p).2‖ ^ m₁ : ℝ) : ℂ) *
        f₁ (UnitTangentBundle.normalizeTangent (intLift c q.proj p))) *
      (((‖(intLift c q.proj p).2‖ ^ m₂ : ℝ) : ℂ) *
        f₂ (UnitTangentBundle.normalizeTangent (intLift c q.proj p)))
    rw [Real.rpow_add (norm_pos_iff.mpr hpne), Complex.ofReal_mul]
    ring
  have hcongr : intBracket c q.proj (m₁ + m₂) m₃ (f₁ * f₂) g q =
      eucPoissonBracket
        (fun p ↦ (UnitTangentBundle.homogExt m₁ f₁ ∘ intLift c q.proj) p *
          (UnitTangentBundle.homogExt m₂ f₂ ∘ intLift c q.proj) p)
        (UnitTangentBundle.homogExt m₃ g ∘ intLift c q.proj)
        (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q) :=
    eucPoissonBracket_congr hmul EventuallyEq.rfl
  rw [hcongr, eucPoissonBracket_mul_left
    (intBracket_differentiableAt c hρ m₁ f₁ hpos) (intBracket_differentiableAt c hρ m₂ f₂ hpos)]
  simp only [Function.comp_apply, intLift_intCovector c q.proj hsrc hpos,
    UnitTangentBundle.homogExt_toTangent]
  rfl

lemma bPoissonBracket_mul_right (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (m₁ m₂ m₃ : ℝ)
    (f g₁ g₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ m₁ (m₂ + m₃) f (g₁ * g₂) =
      g₁ * bPoissonBracket c hρ m₁ m₃ f g₂ + g₂ * bPoissonBracket c hρ m₁ m₂ f g₁ := by
  rw [bPoissonBracket_skew, bPoissonBracket_mul_left, neg_add,
    ← mul_neg, ← mul_neg, ← bPoissonBracket_skew, ← bPoissonBracket_skew]

/-! ### Section 4: Generator Bracket Identities -/

lemma bPoissonBracket_pullback_pullback (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ 0 0
      (f.comp UnitTangentBundle.baseProj) (g.comp UnitTangentBundle.baseProj) = 0 := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) q.proj
  rw [bPoissonBracket_eq_intBracket c hρ q.proj 0 0 _ _ hsrc hpos]
  let e := extChartAt (𝓡∂ (n + 1)) q.proj
  have hz : e q.proj ∈ e.target := e.map_source hsrc
  have hnhds : e.target ∈ 𝓝 (e q.proj) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) q.proj hsrc ((hρ.pos_iff_isInteriorPoint _).mp hpos)
  have hsymm_at : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞ e.symm (e q.proj) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) q.proj (e q.proj) hz).contMDiffAt hnhds
  have hf_diff : DifferentiableAt ℝ (f ∘ e.symm) (e q.proj) :=
    (contMDiffAt_iff_contDiffAt.mp ((f.contMDiff _).comp (e q.proj) hsymm_at)).differentiableAt
      (by simp)
  have hg_diff : DifferentiableAt ℝ (g ∘ e.symm) (e q.proj) :=
    (contMDiffAt_iff_contDiffAt.mp ((g.contMDiff _).comp (e q.proj) hsymm_at)).differentiableAt
      (by simp)
  have hhom_base : ∀ (h : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯),
      (UnitTangentBundle.homogExt 0 (h.comp UnitTangentBundle.baseProj) ∘ intLift c q.proj) =
        fun p : Euc n × Euc n ↦ (h ∘ e.symm) p.1 := fun h ↦ by
    funext p
    change ((‖(intLift c q.proj p).2‖ ^ (0 : ℝ) : ℝ) : ℂ) *
        h (UnitTangentBundle.normalizeTangent (intLift c q.proj p)).proj = h (e.symm p.1)
    rw [Real.rpow_zero, Complex.ofReal_one, one_mul, UnitTangentBundle.normalizeTangent_proj]
    rfl
  change eucPoissonBracket
      (UnitTangentBundle.homogExt 0 (f.comp UnitTangentBundle.baseProj) ∘ intLift c q.proj)
      (UnitTangentBundle.homogExt 0 (g.comp UnitTangentBundle.baseProj) ∘ intLift c q.proj)
      (e q.proj, intCovector c q.proj q) = 0
  rw [hhom_base f, hhom_base g, eucPoissonBracket_base_base hf_diff hg_diff]

/-- Coordinate representation of a real derivation $\delta$ in `extChartAt (𝓡∂ (n + 1)) x₀`. -/
private def coordVF (x₀ : X)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (z : Euc n) : Euc n :=
  (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀).continuousLinearMapAt ℝ
    ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)
    (realDerivationVectorField δ ((extChartAt (𝓡∂ (n + 1)) x₀).symm z))

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma differentiableAt_coordVF (hρ : IsSmoothBoundaryDefFun ρ) (x₀ : X)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hpos : 0 < ρ x₀) :
    DifferentiableAt ℝ (coordVF x₀ δ) (extChartAt (𝓡∂ (n + 1)) x₀ x₀) := by
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) x₀
  have hz : e x₀ ∈ e.target := e.map_source hsrc
  have hnhds : e.target ∈ 𝓝 (e x₀) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hsrc ((hρ.pos_iff_isInteriorPoint _).mp hpos)
  have hsymm : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞ e.symm (e x₀) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) x₀ (e x₀) hz).contMDiffAt hnhds
  have hsec : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)).tangent ∞
      (fun z ↦ T% (realDerivationVectorField δ) (e.symm z)) (e x₀) :=
    ((contMDiff_realDerivationVectorField δ) (e.symm (e x₀))).comp (e x₀) hsymm
  have htr : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞
      (fun z ↦ (tr (T% (realDerivationVectorField δ) (e.symm z))).2) (e x₀) := by
    have hleft : e.symm (e x₀) = x₀ := e.left_inv hsrc
    have h := (contMDiffAt_totalSpace_iff.mp hsec).2
    simpa [tr, hleft] using h
  have hcongr : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞ (coordVF x₀ δ) (e x₀) := by
    refine htr.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz'
    have hy : e.symm z ∈ tr.baseSet := by
      simpa [tr, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        e.map_target hz'
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr hy _
  exact (contMDiffAt_iff_contDiffAt.mp hcongr).differentiableAt (by simp)

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma fderiv_comp_symm_coordVF (hρ : IsSmoothBoundaryDefFun ρ) (x₀ : X)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) {z : Euc n}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) x₀).symm z)) :
    fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) x₀).symm) z (coordVF x₀ δ z) =
      δ f ((extChartAt (𝓡∂ (n + 1)) x₀).symm z) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀
  let y := e.symm z
  have hy_src : y ∈ e.source := e.map_target hz
  have hy_ch : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
    simpa [e, extChartAt_source] using hy_src
  have hnhds : e.target ∈ 𝓝 z := by
    have hright : e y = z := e.right_inv hz
    rw [← hright]
    exact TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hy_src ((hρ.pos_iff_isInteriorPoint _).mp hpos)
  have hmd_f : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f y :=
    f.contMDiff.mdifferentiable (by simp) y
  have hmd_es : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) x₀ z hz).contMDiffAt
      hnhds).mdifferentiableAt (by simp)
  have hcomp_mf := (hmd_f.hasMFDerivAt.comp z hmd_es.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at hcomp_mf
  have htr_symm : tr.symmL ℝ y = mfderiv 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) e.symm z := by
    have h := TangentBundle.symmL_trivializationAt (I := 𝓡∂ (n + 1)) (x₀ := x₀) (x := y) hy_ch
    have hran : range (𝓡∂ (n + 1)) ∈ 𝓝 z :=
      Filter.mem_of_superset hnhds (extChartAt_target_subset_range x₀)
    have hright : e y = z := e.right_inv hz
    rwa [hright, mfderivWithin_of_mem_nhds hran] at h
  have hy_base : y ∈ tr.baseSet := by
    simpa [tr, TangentBundle.trivializationAt_baseSet] using hy_ch
  have hu := ContinuousLinearMap.ext_iff.mp hcomp_mf (coordVF x₀ δ z)
  change fderiv ℝ (f ∘ e.symm) z (coordVF x₀ δ z) =
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) f y (mfderiv 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) e.symm z (coordVF x₀ δ z)) at hu
  have hclm : mfderiv 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) e.symm z (coordVF x₀ δ z) =
      realDerivationVectorField δ y := by
    have h1 := ContinuousLinearMap.ext_iff.mp htr_symm.symm (coordVF x₀ δ z)
    refine h1.trans ?_
    dsimp only [coordVF]
    exact tr.symmL_continuousLinearMapAt (R := ℝ) hy_base (realDerivationVectorField δ y)
  rw [hu, hclm, ← mvfderiv_apply_eq_mfderiv_apply]
  exact mvfderiv_realDerivationVectorField δ f y

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma coordVF_lie (hρ : IsSmoothBoundaryDefFun ρ) (x₀ : X)
    (δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hpos : 0 < ρ x₀) :
    coordVF x₀ ⁅δ₁, δ₂⁆ (extChartAt (𝓡∂ (n + 1)) x₀ x₀) =
      fderiv ℝ (coordVF x₀ δ₂) (extChartAt (𝓡∂ (n + 1)) x₀ x₀)
          (coordVF x₀ δ₁ (extChartAt (𝓡∂ (n + 1)) x₀ x₀)) -
        fderiv ℝ (coordVF x₀ δ₁) (extChartAt (𝓡∂ (n + 1)) x₀ x₀)
          (coordVF x₀ δ₂ (extChartAt (𝓡∂ (n + 1)) x₀ x₀)) := by
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) x₀
  have hz₀ : e x₀ ∈ e.target := e.map_source hsrc
  have hleft₀ : e.symm (e x₀) = x₀ := e.left_inv hsrc
  have hnhds : e.target ∈ 𝓝 (e x₀) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hsrc ((hρ.pos_iff_isInteriorPoint _).mp hpos)
  obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := 𝓡∂ (n + 1)) x₀
  have hsymm_cont : ContinuousAt e.symm (e x₀) :=
    (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) x₀ _ hz₀).continuousAt hnhds
  have hpos_mem : {y : X | 0 < ρ y} ∈ 𝓝 (e.symm (e x₀)) := by
    rw [hleft₀]
    exact (isOpen_lt continuous_const ρ.contMDiff.continuous).mem_nhds hpos
  have hF_nhds : ∀ᶠ z in 𝓝 (e x₀), F (e.symm z) = z := by
    have hFe : {y : X | F y = e y} ∈ 𝓝 (e.symm (e x₀)) := by
      rw [hleft₀]; exact hF
    filter_upwards [hnhds, hsymm_cont.preimage_mem_nhds hFe] with z hz hFz
    exact hFz.trans (e.right_inv hz)
  have hcoord : ∀ (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
      (k : Fin (n + 1)),
      let hk : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
        ⟨fun y ↦ F y k, (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp F.contMDiff⟩
      (δ hk ∘ e.symm) =ᶠ[𝓝 (e x₀)] fun z ↦ coordVF x₀ δ z k := by
    intro δ k hk
    filter_upwards [hnhds, hsymm_cont.preimage_mem_nhds hpos_mem,
      hF_nhds.eventually_nhds] with z hz hzpos hFz_loc
    rw [Function.comp_apply, ← fderiv_comp_symm_coordVF hρ x₀ δ hk hz hzpos]
    have heq : (hk ∘ e.symm) =ᶠ[𝓝 z] (EuclideanSpace.proj (𝕜 := ℝ) k) := by
      filter_upwards [hFz_loc] with w hw
      change F (e.symm w) k = w k
      rw [hw]
    rw [heq.fderiv_eq, (EuclideanSpace.proj (𝕜 := ℝ) k).fderiv]
    rfl
  ext k
  let hk : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
    ⟨fun y ↦ F y k, (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp F.contMDiff⟩
  have h12 : (δ₁ (δ₂ hk) ∘ e.symm) (e x₀) =
      (fderiv ℝ (coordVF x₀ δ₂) (e x₀) (coordVF x₀ δ₁ (e x₀))) k := by
    rw [Function.comp_apply, ← fderiv_comp_symm_coordVF hρ x₀ δ₁ (δ₂ hk) hz₀
      (by rwa [hleft₀])]
    have heq : (δ₂ hk ∘ e.symm) =ᶠ[𝓝 (e x₀)] fun z ↦ coordVF x₀ δ₂ z k := hcoord δ₂ k
    rw [heq.fderiv_eq]
    have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).comp (e x₀)
      (differentiableAt_coordVF hρ x₀ δ₂ hpos).hasFDerivAt).fderiv
    exact congrArg (fun T : _ →L[ℝ] _ ↦ T (coordVF x₀ δ₁ (e x₀))) hcomp
  have h21 : (δ₂ (δ₁ hk) ∘ e.symm) (e x₀) =
      (fderiv ℝ (coordVF x₀ δ₁) (e x₀) (coordVF x₀ δ₂ (e x₀))) k := by
    rw [Function.comp_apply, ← fderiv_comp_symm_coordVF hρ x₀ δ₂ (δ₁ hk) hz₀
      (by rwa [hleft₀])]
    have heq : (δ₁ hk ∘ e.symm) =ᶠ[𝓝 (e x₀)] fun z ↦ coordVF x₀ δ₁ z k := hcoord δ₁ k
    rw [heq.fderiv_eq]
    have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).comp (e x₀)
      (differentiableAt_coordVF hρ x₀ δ₁ hpos).hasFDerivAt).fderiv
    exact congrArg (fun T : _ →L[ℝ] _ ↦ T (coordVF x₀ δ₂ (e x₀))) hcomp
  have hlie := (hcoord ⁅δ₁, δ₂⁆ k).self_of_nhds
  dsimp only at hlie
  change (coordVF x₀ ⁅δ₁, δ₂⁆ (e x₀)).ofLp k = _
  rw [← hlie]
  change (δ₁ (δ₂ hk) (e.symm (e x₀)) - δ₂ (δ₁ hk) (e.symm (e x₀))) =
    (fderiv ℝ (coordVF x₀ δ₂) (e x₀) (coordVF x₀ δ₁ (e x₀))) k -
      (fderiv ℝ (coordVF x₀ δ₁) (e x₀) (coordVF x₀ δ₂ (e x₀))) k
  rw [← h12, ← h21]
  rfl

private lemma homogExt_realBVectorFieldSymbol_comp_intLift (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) {q : UnitTangentBundle n X} (hpos : 0 < ρ q.proj) :
    ∀ᶠ p in 𝓝 (extChartAt (𝓡∂ (n + 1)) q.proj q.proj, intCovector c q.proj q),
      (UnitTangentBundle.homogExt 1 (realBVectorFieldSymbol c hρ δ hδ) ∘ intLift c q.proj) p =
        Complex.I * (⟪p.2, coordVF q.proj δ p.1⟫_ℝ : ℂ) := by
  let e := extChartAt (𝓡∂ (n + 1)) q.proj
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) q.proj
  have hz : e q.proj ∈ e.target := e.map_source hsrc
  have hnhds : e.target ∈ 𝓝 (e q.proj) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) q.proj hsrc ((hρ.pos_iff_isInteriorPoint _).mp hpos)
  have hposz : 0 < ρ (e.symm (e q.proj)) := by rwa [e.left_inv hsrc]
  have hlift_cont := (contMDiffAt_intLift c hρ q.proj
    (p₀ := (e q.proj, intCovector c q.proj q)) hz hposz).continuousAt
  have hne : (intLift c q.proj (e q.proj, intCovector c q.proj q)).2 ≠ 0 := by
    rw [intLift_intCovector c q.proj hsrc hpos]
    exact norm_ne_zero_iff.mp (by rw [q.norm_eq_one]; exact one_ne_zero)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hnhds,
    hlift_cont.preimage_mem_nhds (tangent_ne_zero_mem_nhds hne)] with p hp1 hpne
  rw [Function.comp_apply, homogExt_realBVectorFieldSymbol c hρ δ hδ hpne]
  change Complex.I * (⟪(intLift c q.proj p).2,
      realBVectorFieldSection c hρ δ hδ (e.symm p.1)⟫_ℝ : ℂ) =
    Complex.I * (⟪p.2, coordVF q.proj δ p.1⟫_ℝ : ℂ)
  rw [intLift_inner c q.proj hp1, bMap_realBVectorFieldSection c hρ δ hδ]
  rfl

private lemma bPoissonBracket_realBVectorFieldSymbol_pullback_real (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    bPoissonBracket c hρ 1 0 (realBVectorFieldSymbol c hρ δ hδ)
      ((ContMDiffMap.ofReal f).comp UnitTangentBundle.baseProj) =
      (Complex.I • ContMDiffMap.ofReal (δ f)).comp UnitTangentBundle.baseProj := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) q.proj
  rw [bPoissonBracket_eq_intBracket c hρ q.proj 1 0 _ _ hsrc hpos]
  let e := extChartAt (𝓡∂ (n + 1)) q.proj
  have hz : e q.proj ∈ e.target := e.map_source hsrc
  have hnhds : e.target ∈ 𝓝 (e q.proj) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) q.proj hsrc ((hρ.pos_iff_isInteriorPoint _).mp hpos)
  have hsymm_at : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞ e.symm (e q.proj) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) q.proj (e q.proj) hz).contMDiffAt hnhds
  have hf_diff : DifferentiableAt ℝ (f ∘ e.symm) (e q.proj) :=
    (contMDiffAt_iff_contDiffAt.mp ((f.contMDiff _).comp (e q.proj) hsymm_at)).differentiableAt
      (by simp)
  let fc : Euc n → ℂ := fun z ↦ ((f (e.symm z) : ℝ) : ℂ)
  have hfc_diff : DifferentiableAt ℝ fc (e q.proj) :=
    Complex.ofRealCLM.differentiableAt.comp (e q.proj) hf_diff
  have hB_eq : (UnitTangentBundle.homogExt 0
        ((ContMDiffMap.ofReal f).comp UnitTangentBundle.baseProj) ∘ intLift c q.proj) =
      fun p : Euc n × Euc n ↦ fc p.1 := by
    funext p
    change ((‖(intLift c q.proj p).2‖ ^ (0 : ℝ) : ℝ) : ℂ) *
        (ContMDiffMap.ofReal f)
          (UnitTangentBundle.baseProj (UnitTangentBundle.normalizeTangent (intLift c q.proj p))) =
      fc p.1
    rw [Real.rpow_zero, Complex.ofReal_one, one_mul, ContMDiffMap.ofReal_apply,
      UnitTangentBundle.baseProj_apply, UnitTangentBundle.normalizeTangent_proj]
    rfl
  have hcongr : intBracket c q.proj 1 0 (realBVectorFieldSymbol c hρ δ hδ)
      ((ContMDiffMap.ofReal f).comp UnitTangentBundle.baseProj) q =
    eucPoissonBracket
      (fun r : Euc n × Euc n ↦ Complex.I * (⟪r.2, coordVF q.proj δ r.1⟫_ℝ : ℂ))
      (fun r : Euc n × Euc n ↦ fc r.1)
      (e q.proj, intCovector c q.proj q) :=
    eucPoissonBracket_congr (homogExt_realBVectorFieldSymbol_comp_intLift c hρ δ hδ hpos)
      (Filter.Eventually.of_forall fun p ↦ congrFun hB_eq p)
  rw [hcongr, eucPoissonBracket_linear_base (differentiableAt_coordVF hρ q.proj δ hpos) hfc_diff]
  have hcomp_fd := (Complex.ofRealCLM.hasFDerivAt.comp (e q.proj) hf_diff.hasFDerivAt).fderiv
  have hval := congrArg (fun T : _ →L[ℝ] _ ↦ T (coordVF q.proj δ (e q.proj))) hcomp_fd
  change fderiv ℝ fc (e q.proj) (coordVF q.proj δ (e q.proj)) =
    ((fderiv ℝ (f ∘ e.symm) (e q.proj) (coordVF q.proj δ (e q.proj)) : ℝ) : ℂ) at hval
  rw [hval, fderiv_comp_symm_coordVF hρ q.proj δ f hz (by rwa [e.left_inv hsrc]), e.left_inv hsrc]
  rw [ContMDiffMap.comp_apply, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
    UnitTangentBundle.baseProj_apply]

lemma bPoissonBracket_bVectorFieldSymbol_pullback (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    bPoissonBracket c hρ 1 0 (bVectorFieldSymbol c hρ V hV)
      (f.comp UnitTangentBundle.baseProj) =
      (Complex.I • V f).comp UnitTangentBundle.baseProj := by
  have hf_split : f = ContMDiffMap.ofReal f.re + Complex.I • ContMDiffMap.ofReal f.im :=
    (ContMDiffMap.ofReal_re_add_I_smul_im f).symm
  have hf_pb : f.comp UnitTangentBundle.baseProj =
      (ContMDiffMap.ofReal f.re).comp UnitTangentBundle.baseProj +
        Complex.I • (ContMDiffMap.ofReal f.im).comp UnitTangentBundle.baseProj := by
    ext q
    simp only [ContMDiffMap.comp_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.complex_smul_apply, UnitTangentBundle.baseProj_apply]
    simpa only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply] using
      congrArg (fun h : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ h q.proj) hf_split
  have hV_split : bVectorFieldSymbol c hρ V hV =
      realBVectorFieldSymbol c hρ V.re (isRealBVectorField_re hV) +
        Complex.I • realBVectorFieldSymbol c hρ V.im (isRealBVectorField_im hV) := rfl
  rw [hV_split, hf_pb,
    bPoissonBracket_add_left, bPoissonBracket_smul_left,
    bPoissonBracket_add_right, bPoissonBracket_add_right,
    bPoissonBracket_smul_right, bPoissonBracket_smul_right,
    bPoissonBracket_realBVectorFieldSymbol_pullback_real,
    bPoissonBracket_realBVectorFieldSymbol_pullback_real,
    bPoissonBracket_realBVectorFieldSymbol_pullback_real,
    bPoissonBracket_realBVectorFieldSymbol_pullback_real]
  ext q
  have hVf : V f q.proj =
      ((V.re f.re q.proj - V.im f.im q.proj : ℝ) : ℂ) +
        Complex.I * ((V.re f.im q.proj + V.im f.re q.proj : ℝ) : ℂ) := by
    conv_lhs => rw [hf_split]
    rw [map_add, V.map_smul]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply]
    have h1 : V (ContMDiffMap.ofReal f.re) q.proj =
        ((V.re f.re q.proj : ℝ) : ℂ) + Complex.I * ((V.im f.re q.proj : ℝ) : ℂ) := by
      rw [← Complex.re_add_im (V (ContMDiffMap.ofReal f.re) q.proj)]
      simp [Derivation.re_apply, Derivation.im_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply,
        mul_comm]
    have h2 : V (ContMDiffMap.ofReal f.im) q.proj =
        ((V.re f.im q.proj : ℝ) : ℂ) + Complex.I * ((V.im f.im q.proj : ℝ) : ℂ) := by
      rw [← Complex.re_add_im (V (ContMDiffMap.ofReal f.im) q.proj)]
      simp [Derivation.re_apply, Derivation.im_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply,
        mul_comm]
    rw [h1, h2]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
    ContMDiffMap.comp_apply, ContMDiffMap.ofReal_apply, UnitTangentBundle.baseProj_apply]
  rw [hVf]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma isRealBVectorField_lie
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂) :
    IsRealBVectorField ρ ⁅δ₁, δ₂⁆ := by
  rcases h₁ with ⟨g₁, hg₁⟩
  rcases h₂ with ⟨g₂, hg₂⟩
  refine ⟨δ₁ g₂ - δ₂ g₁, ?_⟩
  rw [Derivation.commutator_apply, hg₁, hg₂, δ₁.leibniz, δ₂.leibniz, hg₁, hg₂]
  simp only [smul_eq_mul]
  ring

private lemma bPoissonBracket_realBVectorFieldSymbol_realBVectorFieldSymbol (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂) :
    bPoissonBracket c hρ 1 1 (realBVectorFieldSymbol c hρ δ₁ h₁)
      (realBVectorFieldSymbol c hρ δ₂ h₂) =
      Complex.I • realBVectorFieldSymbol c hρ ⁅δ₁, δ₂⁆ (isRealBVectorField_lie h₁ h₂) := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  have hsrc := mem_extChartAt_source (I := 𝓡∂ (n + 1)) q.proj
  rw [bPoissonBracket_eq_intBracket c hρ q.proj 1 1 _ _ hsrc hpos]
  let e := extChartAt (𝓡∂ (n + 1)) q.proj
  have hcongr : intBracket c q.proj 1 1 (realBVectorFieldSymbol c hρ δ₁ h₁)
      (realBVectorFieldSymbol c hρ δ₂ h₂) q =
    eucPoissonBracket
      (fun r : Euc n × Euc n ↦ Complex.I * (⟪r.2, coordVF q.proj δ₁ r.1⟫_ℝ : ℂ))
      (fun r : Euc n × Euc n ↦ Complex.I * (⟪r.2, coordVF q.proj δ₂ r.1⟫_ℝ : ℂ))
      (e q.proj, intCovector c q.proj q) :=
    eucPoissonBracket_congr
      (homogExt_realBVectorFieldSymbol_comp_intLift c hρ δ₁ h₁ hpos)
      (homogExt_realBVectorFieldSymbol_comp_intLift c hρ δ₂ h₂ hpos)
  rw [hcongr, eucPoissonBracket_linear_linear
    (differentiableAt_coordVF hρ q.proj δ₁ hpos) (differentiableAt_coordVF hρ q.proj δ₂ hpos),
    ← coordVF_lie hρ q.proj δ₁ δ₂ hpos]
  have hself := (homogExt_realBVectorFieldSymbol_comp_intLift c hρ ⁅δ₁, δ₂⁆
    (isRealBVectorField_lie h₁ h₂) hpos).self_of_nhds
  rw [Function.comp_apply, intLift_intCovector c q.proj hsrc hpos,
    UnitTangentBundle.homogExt_toTangent] at hself
  rw [← hself, ContMDiffMap.complex_smul_apply]

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma derivation_re_lie (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) :
    ⁅V, W⁆.re = ⁅V.re, W.re⁆ - ⁅V.im, W.im⁆ := by
  ext f x
  have hVW : ∀ (A B : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _),
      (A (B (ContMDiffMap.ofReal f)) x).re = A.re (B.re f) x - A.im (B.im f) x := fun A B ↦ by
    have hB : B (ContMDiffMap.ofReal f) =
        ContMDiffMap.ofReal (B.re f) + Complex.I • ContMDiffMap.ofReal (B.im f) := by
      simpa only [Derivation.re_apply, Derivation.im_apply] using
        (ContMDiffMap.ofReal_re_add_I_smul_im (B (ContMDiffMap.ofReal f))).symm
    rw [hB, map_add, A.map_smul]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
      Derivation.re_apply, Derivation.im_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  simp only [Derivation.re_apply, ContMDiffMap.re_apply, sub_apply, Derivation.commutator_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply, Complex.sub_re]
  rw [hVW V W, hVW W V]
  simp only [Derivation.re_apply, Derivation.im_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply]
  ring

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma derivation_im_lie (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) :
    ⁅V, W⁆.im = ⁅V.re, W.im⁆ + ⁅V.im, W.re⁆ := by
  ext f x
  have hVW : ∀ (A B : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _),
      (A (B (ContMDiffMap.ofReal f)) x).im = A.re (B.im f) x + A.im (B.re f) x := fun A B ↦ by
    have hB : B (ContMDiffMap.ofReal f) =
        ContMDiffMap.ofReal (B.re f) + Complex.I • ContMDiffMap.ofReal (B.im f) := by
      simpa only [Derivation.re_apply, Derivation.im_apply] using
        (ContMDiffMap.ofReal_re_add_I_smul_im (B (ContMDiffMap.ofReal f))).symm
    rw [hB, map_add, A.map_smul]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
      Derivation.re_apply, Derivation.im_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  simp only [Derivation.im_apply, ContMDiffMap.im_apply, add_apply, Derivation.commutator_apply,
    ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply, Complex.sub_im]
  rw [hVW V W, hVW W V]
  simp only [Derivation.re_apply, Derivation.im_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply]
  ring

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma isRealBVectorField_add
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂) :
    IsRealBVectorField ρ (δ₁ + δ₂) := by
  rcases h₁ with ⟨g₁, hg₁⟩
  rcases h₂ with ⟨g₂, hg₂⟩
  exact ⟨g₁ + g₂, by rw [add_apply, hg₁, hg₂]; ring⟩

omit [T2Space X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma isRealBVectorField_sub
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂) :
    IsRealBVectorField ρ (δ₁ - δ₂) := by
  rcases h₁ with ⟨g₁, hg₁⟩
  rcases h₂ with ⟨g₂, hg₂⟩
  exact ⟨g₁ - g₂, by rw [sub_apply, hg₁, hg₂]; ring⟩

private lemma realBVectorFieldSymbol_add (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂) :
    realBVectorFieldSymbol c hρ (δ₁ + δ₂) (isRealBVectorField_add h₁ h₂) =
      realBVectorFieldSymbol c hρ δ₁ h₁ + realBVectorFieldSymbol c hρ δ₂ h₂ := by
  refine eq_of_eq_on_interior hρ fun q hpos ↦ ?_
  have h12 : realBVectorFieldSection c hρ (δ₁ + δ₂) (isRealBVectorField_add h₁ h₂) q.proj =
      realBVectorFieldSection c hρ δ₁ h₁ q.proj + realBVectorFieldSection c hρ δ₂ h₂ q.proj := by
    rw [realBVectorFieldSection_eq_bMapInv c hρ _ _ hpos,
      realBVectorFieldSection_eq_bMapInv c hρ _ _ hpos,
      realBVectorFieldSection_eq_bMapInv c hρ _ _ hpos, ← map_add]
    congr 1
    apply (boundaryPointDerivationEquivTangentSpace q.proj).symm.injective
    rw [map_add]
    change (boundaryPointDerivationEquivTangentSpace q.proj).symm
        (boundaryPointDerivationEquivTangentSpace q.proj (Derivation.evalAt q.proj (δ₁ + δ₂))) =
      (boundaryPointDerivationEquivTangentSpace q.proj).symm
        (boundaryPointDerivationEquivTangentSpace q.proj (Derivation.evalAt q.proj δ₁)) +
      (boundaryPointDerivationEquivTangentSpace q.proj).symm
        (boundaryPointDerivationEquivTangentSpace q.proj (Derivation.evalAt q.proj δ₂))
    simp only [LinearEquiv.symm_apply_apply]
    ext f
    rfl
  change Complex.I * (⟪q.toTangent.2,
      realBVectorFieldSection c hρ (δ₁ + δ₂) (isRealBVectorField_add h₁ h₂) q.proj⟫_ℝ : ℂ) =
    Complex.I * (⟪q.toTangent.2, realBVectorFieldSection c hρ δ₁ h₁ q.proj⟫_ℝ : ℂ) +
      Complex.I * (⟪q.toTangent.2, realBVectorFieldSection c hρ δ₂ h₂ q.proj⟫_ℝ : ℂ)
  rw [h12, inner_add_right, Complex.ofReal_add, mul_add]

private lemma realBVectorFieldSymbol_sub (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {δ₁ δ₂ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (h₁ : IsRealBVectorField ρ δ₁) (h₂ : IsRealBVectorField ρ δ₂) :
    realBVectorFieldSymbol c hρ (δ₁ - δ₂) (isRealBVectorField_sub h₁ h₂) =
      realBVectorFieldSymbol c hρ δ₁ h₁ - realBVectorFieldSymbol c hρ δ₂ h₂ := by
  have heq : (δ₁ - δ₂) + δ₂ = δ₁ := sub_add_cancel δ₁ δ₂
  have hsum : realBVectorFieldSymbol c hρ δ₁ h₁ =
      realBVectorFieldSymbol c hρ (δ₁ - δ₂) (isRealBVectorField_sub h₁ h₂) +
        realBVectorFieldSymbol c hρ δ₂ h₂ := by
    ext q
    rw [← realBVectorFieldSymbol_eq_of_eq c hρ heq
      (isRealBVectorField_add (isRealBVectorField_sub h₁ h₂) h₂) h₁ q]
    exact congrArg (fun h ↦ h q) (realBVectorFieldSymbol_add c hρ (isRealBVectorField_sub h₁ h₂) h₂)
  exact eq_sub_of_add_eq hsum.symm

lemma bPoissonBracket_bVectorFieldSymbol_bVectorFieldSymbol (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _)
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    bPoissonBracket c hρ 1 1 (bVectorFieldSymbol c hρ V hV) (bVectorFieldSymbol c hρ W hW) =
      Complex.I • bVectorFieldSymbol c hρ ⁅V, W⁆ (isBVectorField_lie hV hW) := by
  have hV_split : bVectorFieldSymbol c hρ V hV =
      realBVectorFieldSymbol c hρ V.re (isRealBVectorField_re hV) +
        Complex.I • realBVectorFieldSymbol c hρ V.im (isRealBVectorField_im hV) := rfl
  have hW_split : bVectorFieldSymbol c hρ W hW =
      realBVectorFieldSymbol c hρ W.re (isRealBVectorField_re hW) +
        Complex.I • realBVectorFieldSymbol c hρ W.im (isRealBVectorField_im hW) := rfl
  rw [hV_split, hW_split,
    bPoissonBracket_add_left, bPoissonBracket_smul_left,
    bPoissonBracket_add_right, bPoissonBracket_add_right,
    bPoissonBracket_smul_right, bPoissonBracket_smul_right,
    bPoissonBracket_realBVectorFieldSymbol_realBVectorFieldSymbol,
    bPoissonBracket_realBVectorFieldSymbol_realBVectorFieldSymbol,
    bPoissonBracket_realBVectorFieldSymbol_realBVectorFieldSymbol,
    bPoissonBracket_realBVectorFieldSymbol_realBVectorFieldSymbol]
  have hrr := isRealBVectorField_lie (isRealBVectorField_re hV) (isRealBVectorField_re hW)
  have hii := isRealBVectorField_lie (isRealBVectorField_im hV) (isRealBVectorField_im hW)
  have hri := isRealBVectorField_lie (isRealBVectorField_re hV) (isRealBVectorField_im hW)
  have hir := isRealBVectorField_lie (isRealBVectorField_im hV) (isRealBVectorField_re hW)
  have hre_mem := isRealBVectorField_sub hrr hii
  have him_mem := isRealBVectorField_add hri hir
  ext q
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
    bVectorFieldSymbol_apply]
  rw [realBVectorFieldSymbol_eq_of_eq c hρ (derivation_re_lie V W) _ hre_mem q,
    realBVectorFieldSymbol_eq_of_eq c hρ (derivation_im_lie V W) _ him_mem q,
    realBVectorFieldSymbol_sub c hρ hrr hii, realBVectorFieldSymbol_add c hρ hri hir]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, Pi.sub_apply, Pi.add_apply]
  ring_nf
  simp [Complex.I_sq]
  ring

end GlobalBracket

end Microlocal
