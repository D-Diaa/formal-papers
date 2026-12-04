module

public import PaperLib.Algebra.DifferentialGraded.FilteredAInfinity
public import PaperLib.Geometry.Symplectic.JHolomorphicGromov
public import PaperLib.Geometry.SymplecticContact.LagrangianCoisotropic
public import PaperLib.Geometry.SymplecticContact.MaslovClass
public import PaperLib.Geometry.SymplecticFloer.ActionFiltration
public import PaperLib.Geometry.SymplecticFloer.LagrangianFloer
public import Mathlib.Algebra.Colimit.Module
public import TauCeti.CategoryTheory.AInfinity.Functor.QuasiEquivalence

/-!
# Lagrangian Floer Cohomology, FOOO Bounding Cochains, Fukaya Categories, and Wrapped Floer Theory

This module develops Lagrangian Floer cohomology, Fukaya–Oh–Ohta–Ono (FOOO) Maurer–Cartan
bounding cochains and disk-curvature obstructions, energy-filtered Fukaya $A_\infty$-categories and
their Donaldson–Fukaya homotopy categories, wrapped Floer directed systems and colimits, and exact
versus non-exact geometric separating models under standard Lean axioms:

1. **Exact Lagrangian branes, intersection action potentials, and Maslov grading laws**:
   `PaperLib.Symplectic.ExactLagrangianBrane` packaging smooth exact Lagrangian embeddings
   $f \colon L \to M$ ($f^* \theta = dh$) together with real phase lifts,
   `PaperLib.Symplectic.exactIntersectionAction` and `PaperLib.Symplectic.exactPhaseJump`
   satisfying skew-symmetry, cyclic polygon telescoping (`cyclicPolygon_primitiveJump_sum_eq_zero`),
   exact holomorphic triangle action subadditivity under nonnegative disk area, and Maslov-index
   vanishing on exact gradient Lagrangian graphs versus Maslov index $2$ on the non-exact unit
   circle $S^1 \subset \mathbb{C}$.
2. **Lagrangian Floer cochain complexes and FOOO Maurer–Cartan unobstructedness**:
   `PaperLib.Symplectic.LagrangianFloerCochainComplex` on `TauCeti.NovikovModule` with
   action-increasing strip differential, `lagrangianFloerCohomology`, continuation homotopy
   invariance, and FOOO unobstructedness / leading-disk Maslov-$2$ obstruction theorems over
   `TauCeti.CurvedFilteredAInfinityAlgebra` together with the three-regime separating theorem
   contrasting flat unobstructed, disk-obstructed, and curved-yet-unobstructed Lagrangian algebras.
3. **Energy-filtered Fukaya $A_\infty$-categories and Donaldson–Fukaya homotopy categories**:
   `PaperLib.Symplectic.FilteredFukayaCategory` extending `TauCeti.AInfinityCategory` with
   decreasing polygon-area filtrations on morphism complexes respected by $\mathfrak{m}_1$ and
   $\mathfrak{m}_2$, the Donaldson–Fukaya category `donaldsonFukayaCategory`
   (`TauCeti.AInfinityHomotopyCategory`), associativity of triangle composition on cohomology,
   uniqueness of cohomological units, and categorical equivalence under Seidel quasi-equivalences.
4. **Wrapped Floer directed towers and colimit wrapped Floer cohomology**:
   `PaperLib.Symplectic.WrappedFloerTower` over directed slope preorders, `wrappedFloerCohomology`
   realized via `Module.DirectLimit`, slope inclusions, universal colimit descent, finite-slope
   generation, and exact vanishing characterization by eventual continuation annihilation.
5. **Exact cylinder non-displaceability versus non-exact plane circle displacement**:
   `PaperLib.Symplectic.isExactLagrangianEmbedding_cylinderZeroSection` and a complete geometric
   contrast between $S^1 \times \{0\} \subset S^1 \times \mathbb{R}$ and $S^1 \subset \mathbb{R}^2$.
-/

public section

noncomputable section

open CategoryTheory Function Manifold Module Set Symplectic Topology
open scoped ContDiff Manifold

namespace PaperLib.Symplectic

open TauCeti

/-! ### 1. Exact Lagrangian Branes, Intersection Potentials, and Maslov Grading -/

section ExactLagrangianBranes

/-- An **exact graded Lagrangian brane** in an exact manifold $(M, \sigma, \theta)$ with
nondegenerate two-form $\sigma$: a smooth exact Lagrangian embedding $f \colon L \hookrightarrow M$
with Liouville primitive $h \in C^\infty(L)$ ($f^* \theta = dh$) and a real Maslov phase lift
$\tilde\alpha \colon L \to \mathbb{R}$. -/
structure ExactLagrangianBrane
    {E H_mod M F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H_mod]
    {I_mod : ModelWithCorners ℝ E H_mod} [TopologicalSpace M] [ChartedSpace H_mod M]
    [IsManifold I_mod ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    (J : ModelWithCorners ℝ F H') (L : Type*) [TopologicalSpace L] [ChartedSpace H' L]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsNondegenerate) (θ : SmoothForm I_mod M ℝ 1) where
  /-- Underlying smooth Lagrangian embedding $L \hookrightarrow M$. -/
  emb : L → M
  /-- Smooth primitive $h \colon L \to \mathbb{R}$ satisfying $\mathrm{emb}^* \theta = dh$. -/
  primitive : L → ℝ
  /-- Exact Lagrangian embedding proof. -/
  isExact : IsExactLagrangianEmbedding J hσ θ emb primitive
  /-- Real Maslov grading phase lift $\tilde\alpha \colon L \to \mathbb{R}$. -/
  phaseLift : L → ℝ

namespace ExactLagrangianBrane

variable {E H_mod M F₀ H₀ L₀ F₁ H₁ L₁ F₂ H₂ L₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H_mod]
  {I_mod : ModelWithCorners ℝ E H_mod} [TopologicalSpace M] [ChartedSpace H_mod M]
  [IsManifold I_mod ∞ M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [TopologicalSpace H₀]
  {J₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace L₀] [ChartedSpace H₀ L₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ F₁ H₁} [TopologicalSpace L₁] [ChartedSpace H₁ L₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace H₂]
  {J₂ : ModelWithCorners ℝ F₂ H₂} [TopologicalSpace L₂] [ChartedSpace H₂ L₂]
  {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate} {θ : SmoothForm I_mod M ℝ 1}

/-- Exact intersection action jump $\mathcal{A}_{B_0, B_1}(p_0, p_1) = h_1(p_1) - h_0(p_0)$ at a
chords/intersection pair $(p_0, p_1) \in L_0 \times L_1$ with $B_0(p_0) = B_1(p_1)$. -/
def exactIntersectionAction
    (B₀ : ExactLagrangianBrane J₀ L₀ hσ θ) (B₁ : ExactLagrangianBrane J₁ L₁ hσ θ)
    (p₀ : L₀) (p₁ : L₁) : ℝ :=
  B₁.primitive p₁ - B₀.primitive p₀

/-- Definitional expansion of `ExactLagrangianBrane.exactIntersectionAction`. -/
theorem exactIntersectionAction_def
    (B₀ : ExactLagrangianBrane J₀ L₀ hσ θ) (B₁ : ExactLagrangianBrane J₁ L₁ hσ θ)
    (p₀ : L₀) (p₁ : L₁) :
    exactIntersectionAction B₀ B₁ p₀ p₁ = B₁.primitive p₁ - B₀.primitive p₀ := by rfl

/-- Grading phase jump $\tilde\alpha_1(p_1) - \tilde\alpha_0(p_0)$ between exact branes. -/
def exactPhaseJump
    (B₀ : ExactLagrangianBrane J₀ L₀ hσ θ) (B₁ : ExactLagrangianBrane J₁ L₁ hσ θ)
    (p₀ : L₀) (p₁ : L₁) : ℝ :=
  B₁.phaseLift p₁ - B₀.phaseLift p₀

/-- Skew-symmetry of `exactIntersectionAction` upon reversing the order of two exact branes. -/
theorem exactIntersectionAction_swap
    (B₀ : ExactLagrangianBrane J₀ L₀ hσ θ) (B₁ : ExactLagrangianBrane J₁ L₁ hσ θ)
    (p₀ : L₀) (p₁ : L₁) :
    exactIntersectionAction B₁ B₀ p₁ p₀ = -exactIntersectionAction B₀ B₁ p₀ p₁ := by
  simp only [exactIntersectionAction_def]
  ring

/-- Vanishing of `exactIntersectionAction` at a diagonal self-intersection point $(p, p)$. -/
@[simp]
theorem exactIntersectionAction_self (B₀ : ExactLagrangianBrane J₀ L₀ hσ θ) (p : L₀) :
    exactIntersectionAction B₀ B₀ p p = 0 := by
  simp only [exactIntersectionAction_def, sub_self]

/-- **Exact triangle cocycle law**: for three exact branes $B_0, B_1, B_2$, the intersection action
satisfies $\mathcal{A}_{B_0, B_2}(p_0, p_2) =
\mathcal{A}_{B_0, B_1}(p_0, p_1) + \mathcal{A}_{B_1, B_2}(p_1, p_2)$. -/
theorem exactIntersectionAction_triangle
    (B₀ : ExactLagrangianBrane J₀ L₀ hσ θ) (B₁ : ExactLagrangianBrane J₁ L₁ hσ θ)
    (B₂ : ExactLagrangianBrane J₂ L₂ hσ θ) (p₀ : L₀) (p₁ : L₁) (p₂ : L₂) :
    exactIntersectionAction B₀ B₂ p₀ p₂ =
      exactIntersectionAction B₀ B₁ p₀ p₁ + exactIntersectionAction B₁ B₂ p₁ p₂ := by
  simp only [exactIntersectionAction_def]
  ring

/-- **Exact holomorphic triangle action bound**: if a pseudoholomorphic triangle with vertices on
$(B_0, B_1, B_2)$ has nonnegative symplectic area
$0 \le \mathrm{area}(u) = \mathcal{A}_{B_0, B_1}(p_0, p_1) + \mathcal{A}_{B_1, B_2}(p_1, p_2)
  - A_{\mathrm{out}}$, then $A_{\mathrm{out}} \le \mathcal{A}_{B_0, B_2}(p_0, p_2)$. -/
theorem exactTriangle_output_action_le_of_area_nonneg
    (B₀ : ExactLagrangianBrane J₀ L₀ hσ θ) (B₁ : ExactLagrangianBrane J₁ L₁ hσ θ)
    (B₂ : ExactLagrangianBrane J₂ L₂ hσ θ) (p₀ : L₀) (p₁ : L₁) (p₂ : L₂)
    {area A_out : ℝ}
    (hstokes : area =
      exactIntersectionAction B₀ B₁ p₀ p₁ + exactIntersectionAction B₁ B₂ p₁ p₂ - A_out)
    (harea : 0 ≤ area) :
    A_out ≤ exactIntersectionAction B₀ B₂ p₀ p₂ := by
  rw [exactIntersectionAction_triangle B₀ B₁ B₂ p₀ p₁ p₂]
  linarith

end ExactLagrangianBrane

/-- Cyclic telescoping of exact Lagrangian intersection actions around any closed $(k + 1)$-gon of
exact Lagrangian branes $B_0, \dots, B_k$ closing at $(B_{k + 1}, p_{k + 1}) \simeq (B_0, p_0)$:
$\sum_{j = 0}^{k} \mathcal{A}_{B_j, B_{j + 1}}(p_j, p_{j + 1}) = 0$. -/
theorem cyclicPolygon_primitiveJump_sum_eq_zero
    {E H M F H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} {L : ℕ → Type*}
    [∀ j, TopologicalSpace (L j)] [∀ j, ChartedSpace H' (L j)]
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {θ : SmoothForm I M ℝ 1}
    (k : ℕ) (B : ∀ j, ExactLagrangianBrane J (L j) hσ θ) (p : ∀ j, L j)
    (hper : (B (k + 1)).primitive (p (k + 1)) = (B 0).primitive (p 0)) :
    (∑ j ∈ Finset.range (k + 1),
      ExactLagrangianBrane.exactIntersectionAction (B j) (B (j + 1)) (p j) (p (j + 1))) = 0 := by
  simp only [ExactLagrangianBrane.exactIntersectionAction_def]
  rw [Finset.sum_range_sub (fun j ↦ (B j).primitive (p j)) (k + 1), hper, sub_self]

private instance instFactFinrankRealComplexLFF : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

/-- **Maslov obstruction contrast**: every exact gradient Lagrangian graph in $\mathbb{C}^n$ has
identically vanishing Maslov loop index ($\mu = 0$), whereas the non-exact unit circle
$S^1 \subset \mathbb{C}$ carries fundamental Maslov index $2$. -/
theorem exact_gradientGraph_maslov_zero_and_unitCircle_maslov_two
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Λ₀ : Submodule ℝ (EuclideanSpace ℂ (Fin n))}
    (hΛ₀ : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) Complex.I).restrictScalars ℝ) Λ₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} (γ : Path x₀ x₀) :
    lagrangianMaslovIndex hΛ₀
        (isLagrangianEmbedding_gradientLagrangianGraph hf).isImmersion.contMDiff
        ((isLagrangianEmbedding_gradientLagrangianGraph hf).isImmersion.mfderiv_injective (by simp))
        (isLagrangianEmbedding_gradientLagrangianGraph hf).isLagrangianMap γ = 0 ∧
      lagrangianMaslovIndex isMaximalTotallyReal_realSpanOne
        (contMDiff_unitCircleComplex (m := ∞)) injective_mfderiv_unitCircleComplex
        isLagrangianEmbedding_unitCircleComplex.isLagrangianMap Circle.expLoop = 2 :=
  ⟨lagrangianMaslovIndex_gradientLagrangianGraph_eq_zero hf hΛ₀ γ,
   lagrangianMaslovIndex_unitCircleComplex_expLoop⟩

end ExactLagrangianBranes

/-! ### 2. Lagrangian Floer Cochains and FOOO Maurer–Cartan Unobstructedness -/

section LagrangianFloerAndFOOO

/-- A **completed Lagrangian Floer cochain complex** over a commutative ring $R$ on intersection
generators `S`, where the Floer strip differential `diff` increases the cohomological action
potential `chordAction` (equivalently preserves the increasing filtration on
`NovikovModule R (-chordAction)`) and satisfies `diff ∘ₗ diff = 0`. -/
structure LagrangianFloerCochainComplex (R S : Type*) [CommRing R] where
  /-- Symplectic action potential on transverse intersection points / chords
  $x \in L_0 \cap L_1$. -/
  chordAction : S → ℝ
  /-- Completed Lagrangian Floer coboundary operator $\partial_{L_0, L_1}$ counting rigid
  pseudoholomorphic strips. -/
  diff : NovikovModule R (-chordAction) →ₗ[R] NovikovModule R (-chordAction)
  /-- Broken-strip square-zero relation $\partial_{L_0, L_1}^2 = 0$ in the unobstructed regime. -/
  diff_sq : diff ∘ₗ diff = 0
  /-- Positivity of pseudoholomorphic strip area: `diff` does not increase `-chordAction`. -/
  area_filtration : NovikovModule.PreservesActionFiltration diff

namespace LagrangianFloerCochainComplex

variable {R S : Type*} [CommRing R] (CF : LagrangianFloerCochainComplex R S)

/-- Completed Lagrangian Floer cochain module `CF^*(L_0, L_1) = NovikovModule R (-CF.chordAction)`.
-/
abbrev cochains : Type _ := NovikovModule R (-CF.chordAction)

/-- **Lagrangian Floer cohomology** $\mathrm{HF}^*(L_0, L_1) =
\ker(\partial_{L_0, L_1}) / \mathrm{im}(\partial_{L_0, L_1})$. -/
abbrev lagrangianFloerCohomology : Type _ := CF.diff.homology CF.diff_sq

/-- Strip-energy monotonicity of the negative-action level on Lagrangian Floer cochains:
$\ell_{-\mathcal{A}}(\partial_{L_0, L_1} x) \le \ell_{-\mathcal{A}}(x)$. -/
theorem actionLevel_diff_le (x : CF.cochains) :
    NovikovModule.actionLevel (CF.diff x) ≤ NovikovModule.actionLevel x := by
  have h0 : NovikovModule.ShiftsActionBy CF.diff 0 :=
    NovikovModule.preservesActionFiltration_iff_shiftsActionBy_zero.mp CF.area_filtration
  simpa using NovikovModule.shiftsActionBy_iff_actionLevel_le.mp h0 x

/-- Hamiltonian isotope invariance of `lagrangianFloerCohomology` along chain-homotopy inverse
continuation cochain maps $\Phi \colon CF_1 \to CF_2$ and $\Psi \colon CF_2 \to CF_1$. -/
def continuationCohomologyEquiv {S₂ : Type*} (CF₂ : LagrangianFloerCochainComplex R S₂)
    (Φ : CF.cochains →ₗ[R] CF₂.cochains) (Ψ : CF₂.cochains →ₗ[R] CF.cochains)
    (hΦ : Φ ∘ₗ CF.diff = CF₂.diff ∘ₗ Φ) (hΨ : Ψ ∘ₗ CF₂.diff = CF.diff ∘ₗ Ψ)
    (K₁ : CF.cochains →ₗ[R] CF.cochains) (K₂ : CF₂.cochains →ₗ[R] CF₂.cochains)
    (hK₁ : Ψ ∘ₗ Φ - LinearMap.id = CF.diff ∘ₗ K₁ + K₁ ∘ₗ CF.diff)
    (hK₂ : Φ ∘ₗ Ψ - LinearMap.id = CF₂.diff ∘ₗ K₂ + K₂ ∘ₗ CF₂.diff) :
    CF.lagrangianFloerCohomology ≃ₗ[R] CF₂.lagrangianFloerCohomology :=
  LinearEquiv.ofLinearMap
    (LinearMap.homologyMap Φ CF.diff_sq CF₂.diff_sq hΦ)
    (LinearMap.homologyMap Ψ CF₂.diff_sq CF.diff_sq hΨ)
    (LinearMap.ext fun β ↦ by
      obtain ⟨z, rfl⟩ := CF₂.diff.homologyπ_surjective CF₂.diff_sq β
      rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.homologyπ_apply,
        LinearMap.homologyMap_mk, LinearMap.homologyMap_mk, Submodule.Quotient.eq,
        CF₂.diff.mem_boundariesInKer]
      refine ⟨K₂ z.1, ?_⟩
      have hz := LinearMap.congr_fun hK₂ z.1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.add_apply, LinearMap.mem_ker.mp z.2, map_zero, add_zero] at hz
      exact hz.symm)
    (LinearMap.ext fun α ↦ by
      obtain ⟨z, rfl⟩ := CF.diff.homologyπ_surjective CF.diff_sq α
      rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.homologyπ_apply,
        LinearMap.homologyMap_mk, LinearMap.homologyMap_mk, Submodule.Quotient.eq,
        CF.diff.mem_boundariesInKer]
      refine ⟨K₁ z.1, ?_⟩
      have hz := LinearMap.congr_fun hK₁ z.1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.add_apply, LinearMap.mem_ker.mp z.2, map_zero, add_zero] at hz
      exact hz.symm)

end LagrangianFloerCochainComplex

/-- **FOOO unobstructedness in the absence of disk bubbling**: when the Maslov-$2$ disk curvature
$\mathfrak{m}_0(1) = 0$ vanishes on a curved filtered $A_\infty$-algebra $\mathcal{A}$ (as for exact
or $\pi_2(M, L) = 0$ Lagrangians), $0$ is a Maurer–Cartan bounding cochain, $\mathcal{A}$ is
unobstructed, and $\mathfrak{m}_1 \circ \mathfrak{m}_1 = 0$. -/
theorem fooo_unobstructed_and_m_one_sq_zero_of_curvature_eq_zero
    {R H A : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}
    [AddCommGroup A] [Module (NovikovSeries R H N) A] [TopologicalSpace A]
    (𝒜 : CurvedFilteredAInfinityAlgebra R H N A) (hm₀ : 𝒜.curvature = 0) :
    𝒜.IsBoundingCochain 0 ∧ 𝒜.IsUnobstructed ∧
      ∀ x : A, 𝒜.m 1 (fun _ ↦ 𝒜.m 1 (fun _ ↦ x)) = 0 := by
  rw [CurvedFilteredAInfinityAlgebra.curvature_def] at hm₀
  exact ⟨𝒜.isBoundingCochain_zero_of_m_zero_eq_zero hm₀,
    𝒜.isUnobstructed_of_m_zero_eq_zero hm₀,
    𝒜.m_one_m_one_eq_zero_of_m_zero_eq_zero hm₀⟩

/-- **FOOO minimal-area Maslov-$2$ disk obstruction**: if a continuous $\Lambda$-linear coordinate
projection $\pi \colon A \to \Lambda$ detects a nonzero leading disk monomial $r e^h$ in
$\pi(\mathfrak{m}_0)$ whose higher-area remainder and all positive-valuation Maurer–Cartan terms lie
strictly deeper in `periodFiltration`, then $\mathcal{A}$ admits no bounding cochain
(`𝒜.IsObstructed`). -/
theorem fooo_isObstructed_of_minimal_disk_monomial
    {R H A : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ}
    [AddCommGroup A] [Module (NovikovSeries R H N) A] [TopologicalSpace A]
    {𝒜 : CurvedFilteredAInfinityAlgebra R H N A}
    (π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N) (hπ : Continuous π)
    {h : H} {r : R} (hr : r ≠ 0) {C_err : ℝ} (hC : N h < C_err)
    {err : NovikovSeries R H N} (herr : err ∈ NovikovSeries.periodFiltration R N C_err)
    (hm₀ : π (𝒜.m 0 Fin.elim0) = NovikovSeries.single h r + err)
    (hshift : ∀ (δ : ℝ), 0 < δ → ∀ b ∈ 𝒜.grading.piece 1, b ∈ 𝒜.filtration δ →
      ∀ k : ℕ, 1 ≤ k → π (𝒜.mcTerm k b) ∈
        NovikovSeries.periodFiltration R N (min C_err (N h + δ))) :
    𝒜.IsObstructed :=
  𝒜.isObstructed_of_filtration_shift π hπ hr hC herr hm₀ hshift

/-- **Three-regime FOOO Maurer–Cartan separating theorem**: over
$\Lambda_0 = \mathrm{Nov}_{\mathbb{Q}}(\mathbb{R}, \mathrm{id})$ there exist nontrivial curved
filtered $A_\infty$-algebras realizing all three geometric obstruction regimes:
(1) flat unobstructed ($\mathfrak{m}_0 = 0$),
(2) curved and obstructed ($\mathfrak{m}_0 \neq 0$, $\mathfrak{m}_1 \neq 0$, no bounding cochain),
and (3) curved yet unobstructed ($\mathfrak{m}_0 \neq 0$, cancelled by a positive-valuation
bounding cochain). -/
theorem fooo_three_regime_maurercartan_separation :
    (∃ (A : Type) (_ : AddCommGroup A) (_ : Module (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) A)
      (_ : TopologicalSpace A) (_ : Nontrivial A)
      (𝒜 : CurvedFilteredAInfinityAlgebra ℚ ℝ (AddMonoidHom.id ℝ) A),
      𝒜.m 0 Fin.elim0 = 0 ∧ 𝒜.IsUnobstructed) ∧
    (∃ (A : Type) (_ : AddCommGroup A) (_ : Module (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) A)
      (_ : TopologicalSpace A) (_ : Nontrivial A)
      (𝒜 : CurvedFilteredAInfinityAlgebra ℚ ℝ (AddMonoidHom.id ℝ) A),
      𝒜.m 0 Fin.elim0 ≠ 0 ∧ 𝒜.m 1 ≠ 0 ∧ 𝒜.IsObstructed) ∧
    (∃ (A : Type) (_ : AddCommGroup A) (_ : Module (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) A)
      (_ : TopologicalSpace A) (_ : Nontrivial A)
      (𝒜 : CurvedFilteredAInfinityAlgebra ℚ ℝ (AddMonoidHom.id ℝ) A),
      𝒜.m 0 Fin.elim0 ≠ 0 ∧ 𝒜.IsUnobstructed) :=
  ⟨CurvedFilteredAInfinityAlgebra.exists_nontrivial_unobstructed,
   CurvedFilteredAInfinityAlgebra.exists_nontrivial_obstructed,
   CurvedFilteredAInfinityAlgebra.exists_nontrivial_curved_unobstructed⟩

end LagrangianFloerAndFOOO

/-! ### 3. Energy-Filtered Fukaya $A_\infty$-Categories and Donaldson–Fukaya Categories -/

section FilteredFukayaCategory

/-- An **energy-filtered Fukaya $A_\infty$-category** on a graded linear quiver `Obj` over a
commutative ring $R$: an uncurved `TauCeti.AInfinityCategory R Obj` equipped with decreasing real
action/energy filtrations on all morphism complexes $\mathrm{Hom}(L_0, L_1)$ preserved by the strip
differential $\mathfrak{m}_1$ and additive under the holomorphic triangle composition
$\mathfrak{m}_2$. -/
structure FilteredFukayaCategory.{u, v, w} (R : Type w) [CommRing R] (Obj : Type u)
    [GradedLinearQuiver.{u, v, w} R Obj] extends AInfinityCategory R Obj where
  /-- Decreasing real energy filtration on each Floer morphism module $\mathrm{Hom}(X, Y)$. -/
  homFiltration : ∀ (X Y : Obj), ℝ → AddSubgroup (GradedLinearQuiver.homModule (R := R) X Y)
  /-- Larger energy thresholds define smaller subgroups. -/
  homFiltration_antitone : ∀ (X Y : Obj), Antitone (homFiltration X Y)
  /-- Nonnegativity of Floer strip energy: $\mathfrak{m}_1$ preserves every filtration level. -/
  homDifferential_filtration : ∀ (X Y : Obj) (r : ℝ)
    {f : GradedLinearQuiver.homModule (R := R) X Y},
    f ∈ homFiltration X Y r → toAInfinityCategory.homDifferential X Y f ∈ homFiltration X Y r
  /-- Nonnegativity of holomorphic triangle area: $\mathfrak{m}_2(g, f)$ adds filtration levels. -/
  comp_filtration : ∀ (X Y Z : Obj) (r₁ r₂ : ℝ)
    {f : GradedLinearQuiver.homModule (R := R) X Y}
    {g : GradedLinearQuiver.homModule (R := R) Y Z},
    f ∈ homFiltration X Y r₁ → g ∈ homFiltration Y Z r₂ →
      toAInfinityCategory.comp X Y Z g f ∈ homFiltration X Z (r₁ + r₂)

namespace FilteredFukayaCategory

variable {R : Type*} [CommRing R] {Obj : Type*} [GradedLinearQuiver R Obj]
  (ℱ : FilteredFukayaCategory R Obj)

/-- The **Donaldson–Fukaya category** $H^0(\mathcal{F})$ of a cohomologically unital filtered
Fukaya category, realized as `TauCeti.AInfinityHomotopyCategory`. -/
abbrev donaldsonFukayaCategory (hU : ℱ.toAInfinityCategory.CohomologicallyUnital) : Type _ :=
  AInfinityHomotopyCategory ℱ.toAInfinityCategory hU

/-- Square-zero law $\mathfrak{m}_1 \circ \mathfrak{m}_1 = 0$ on every morphism complex
$CF^*(L_0, L_1)$ of `ℱ`. -/
theorem homDifferential_sq_eq_zero (X Y : Obj) :
    ℱ.toAInfinityCategory.homDifferential X Y ∘ₗ
      ℱ.toAInfinityCategory.homDifferential X Y = 0 :=
  ℱ.toAInfinityCategory.homDifferential_comp_homDifferential X Y

/-- Nonnegative-filtration morphisms form a sub-composition law: composing morphisms in filtration
level $\ge 0$ stays in filtration level $\ge 0$. -/
theorem comp_mem_nonneg_filtration (X Y Z : Obj)
    {f : GradedLinearQuiver.homModule (R := R) X Y}
    {g : GradedLinearQuiver.homModule (R := R) Y Z}
    (hf : f ∈ ℱ.homFiltration X Y 0) (hg : g ∈ ℱ.homFiltration Y Z 0) :
    ℱ.toAInfinityCategory.comp X Y Z g f ∈ ℱ.homFiltration X Z 0 := by
  simpa using ℱ.comp_filtration X Y Z 0 0 hf hg

/-- Associativity of the holomorphic triangle product $[\mathfrak{m}_2]$ in the Donaldson–Fukaya
cohomology groups $HF^0(W, Z)$, rectified on chains by the quadrilateral operation
$\mathfrak{m}_3$. -/
theorem donaldsonFukaya_triangle_assoc {W X Y Z : Obj}
    (f : ℱ.toAInfinityCategory.homCohomologyZero W X)
    (g : ℱ.toAInfinityCategory.homCohomologyZero X Y)
    (h : ℱ.toAInfinityCategory.homCohomologyZero Y Z) :
    ℱ.toAInfinityCategory.homCohomologyComp W Y Z
        (ℱ.toAInfinityCategory.homCohomologyComp W X Y f g) h =
      ℱ.toAInfinityCategory.homCohomologyComp W X Z f
        (ℱ.toAInfinityCategory.homCohomologyComp X Y Z g h) :=
  ℱ.toAInfinityCategory.homCohomologyComp_assoc f g h

/-- Uniqueness of cohomological identity morphisms $[e_L] \in HF^0(L, L)$ in `ℱ`. -/
theorem donaldsonFukaya_unit_unique
    {e e' : ∀ X : Obj, GradedLinearQuiver.homModule (R := R) X X}
    (he : ℱ.toAInfinityCategory.CohomologicalUnits e)
    (he' : ℱ.toAInfinityCategory.CohomologicalUnits e') (X : Obj) :
    ℱ.toAInfinityCategory.homClass (e X) (he.cycle X) =
      ℱ.toAInfinityCategory.homClass (e' X) (he'.cycle X) :=
  he.homClass_eq he' X

/-- **Quasi-equivalence invariance of the Donaldson–Fukaya category**: any $A_\infty$
quasi-equivalence $\Phi \colon \mathcal{F}_1 \to \mathcal{F}_2$ between cohomologically unital
filtered Fukaya categories induces a categorical equivalence
$H^0(\mathcal{F}_1) \simeq H^0(\mathcal{F}_2)$ between their Donaldson–Fukaya categories. -/
theorem isEquivalence_donaldsonFukaya_of_isQuasiEquivalence
    {Obj₂ : Type*} [GradedLinearQuiver R Obj₂]
    (ℱ₂ : FilteredFukayaCategory R Obj₂)
    (hU₁ : ℱ.toAInfinityCategory.CohomologicallyUnital)
    (hU₂ : ℱ₂.toAInfinityCategory.CohomologicallyUnital)
    (Φ : AInfinityFunctor ℱ.toAInfinityCategory ℱ₂.toAInfinityCategory)
    (hΦ : Φ.IsQuasiEquivalence hU₂) :
    (Φ.mapHomotopyCategory hU₁ hU₂
      hΦ.isQuasiFullyFaithful.isUnital).IsEquivalence :=
  hΦ.isEquivalence_mapHomotopyCategory hU₁

end FilteredFukayaCategory

end FilteredFukayaCategory

/-! ### 4. Wrapped Floer Directed Systems and Colimit Wrapped Floer Cohomology -/

section WrappedFloerCohomology

/-- A **wrapped Lagrangian Floer directed tower** over a nonempty directed slope preorder `ι` and a
commutative ring $R$, assigning to each wrapping slope $w \in \iota$ the Floer cohomology module
`level w` and monotone continuation maps `continuation w₁ w₂` satisfying the `DirectedSystem`
axioms. -/
structure WrappedFloerTower (R ι : Type*) [CommRing R] [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] [DecidableEq ι] where
  /-- Floer cohomology module $HF^*(L_0, L_1; H_w)$ at wrapping slope $w \in \iota$. -/
  level : ι → Type*
  /-- Additive group structure at each slope. -/
  addCommGroup : ∀ w, AddCommGroup (level w)
  /-- $R$-module structure at each slope. -/
  module : ∀ w, Module R (level w)
  /-- Monotone slope continuation map $HF^*(L_0, L_1; H_{w_1}) \to HF^*(L_0, L_1; H_{w_2})$. -/
  continuation : ∀ w₁ w₂, w₁ ≤ w₂ → @LinearMap R R _ _ (RingHom.id R) (level w₁) (level w₂)
    (addCommGroup w₁).toAddCommMonoid (addCommGroup w₂).toAddCommMonoid (module w₁) (module w₂)
  /-- Identity continuation law at equal slopes. -/
  continuation_self : ∀ w (x : level w), continuation w w (le_refl w) x = x
  /-- Composition law across three ordered slopes $w_1 \le w_2 \le w_3$. -/
  continuation_comp : ∀ {w₁ w₂ w₃} (h₁₂ : w₁ ≤ w₂) (h₂₃ : w₂ ≤ w₃) (x : level w₁),
    continuation w₂ w₃ h₂₃ (continuation w₁ w₂ h₁₂ x) = continuation w₁ w₃ (h₁₂.trans h₂₃) x

namespace WrappedFloerTower

variable {R ι : Type*} [CommRing R] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
  (W : WrappedFloerTower R ι)

attribute [instance] WrappedFloerTower.addCommGroup WrappedFloerTower.module

/-- Every `WrappedFloerTower` forms a `DirectedSystem` of $R$-modules. -/
instance instDirectedSystem : DirectedSystem W.level (fun i j h ↦ W.continuation i j h) where
  map_self i x := W.continuation_self i x
  map_map {_ _ _} h₁₂ h₂₃ x := W.continuation_comp h₁₂ h₂₃ x

/-- **Wrapped Lagrangian Floer cohomology**
$\mathrm{HW}^*(L_0, L_1) = \varinjlim_{w \in \iota} HF^*(L_0, L_1; H_w)$, realized as the module
direct limit along the wrapping continuation tower. -/
abbrev wrappedFloerCohomology : Type _ :=
  Module.DirectLimit W.level W.continuation

/-- Canonical `AddCommGroup` structure on `W.wrappedFloerCohomology`. -/
instance instAddCommGroupWrapped : AddCommGroup W.wrappedFloerCohomology :=
  Module.DirectLimit.addCommGroup W.level W.continuation

/-- Canonical `Module R` structure on `W.wrappedFloerCohomology`. -/
instance instModuleWrapped : Module R W.wrappedFloerCohomology :=
  Module.DirectLimit.module W.level W.continuation

/-- Canonical continuation map from slope $w$ into `W.wrappedFloerCohomology`. -/
abbrev ofSlope (w : ι) : W.level w →ₗ[R] W.wrappedFloerCohomology :=
  Module.DirectLimit.of R ι W.level W.continuation w

/-- Compatibility of `ofSlope` with the wrapping continuation morphisms. -/
theorem ofSlope_continuation {w₁ w₂ : ι} (h : w₁ ≤ w₂) (x : W.level w₁) :
    W.ofSlope w₂ (W.continuation w₁ w₂ h x) = W.ofSlope w₁ x :=
  Module.DirectLimit.of_f

/-- Exhaustion by finite slopes: every class in `W.wrappedFloerCohomology` comes from some finite
wrapping slope $w \in \iota$. -/
theorem exists_ofSlope (z : W.wrappedFloerCohomology) :
    ∃ (w : ι) (x : W.level w), W.ofSlope w x = z :=
  Module.DirectLimit.exists_of z

/-- Universal colimit property of `W.wrappedFloerCohomology` for compatible families of linear maps
out of all finite slopes. -/
abbrev liftWrapped {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ w, W.level w →ₗ[R] P)
    (hg : ∀ w₁ w₂ (h : w₁ ≤ w₂) x, g w₂ (W.continuation w₁ w₂ h x) = g w₁ x) :
    W.wrappedFloerCohomology →ₗ[R] P :=
  Module.DirectLimit.lift R ι W.level W.continuation g hg

/-- Evaluation of `liftWrapped` on `ofSlope w x`. -/
theorem liftWrapped_ofSlope {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ w, W.level w →ₗ[R] P)
    (hg : ∀ w₁ w₂ (h : w₁ ≤ w₂) x, g w₂ (W.continuation w₁ w₂ h x) = g w₁ x)
    (w : ι) (x : W.level w) :
    W.liftWrapped g hg (W.ofSlope w x) = g w x :=
  Module.DirectLimit.lift_of g hg x

/-- **Eventual-annihilation vanishing criterion**: `W.wrappedFloerCohomology` is trivial if and only
if every finite-slope class is killed by continuation to some larger wrapping slope. -/
theorem subsingleton_wrappedFloerCohomology_iff :
    Subsingleton W.wrappedFloerCohomology ↔
      ∀ (w : ι) (x : W.level w), ∃ (w' : ι) (h : w ≤ w'), W.continuation w w' h x = 0 := by
  constructor
  · intro hsub w x
    have h0 : W.ofSlope w x = 0 := Subsingleton.elim _ _
    exact Module.DirectLimit.of.zero_exact h0
  · intro hkill
    refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_
    obtain ⟨w, x, rfl⟩ := W.exists_ofSlope z
    obtain ⟨w', hw', hx0⟩ := hkill w x
    rw [← W.ofSlope_continuation hw' x, hx0, map_zero]

end WrappedFloerTower

end WrappedFloerCohomology

/-! ### 5. Exact Cylinder Non-Displaceability vs. Non-Exact Circle Displacement -/

section ConcreteLagrangianWitnesses

private instance instFactZeroLtOneLFF : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The zero section $S^1 \times \{0\} \hookrightarrow S^1 \times \mathbb{R}$ is a smooth exact
Lagrangian embedding into $(S^1 \times \mathbb{R}, \sigma_{\mathrm{cyl}}, -\theta_1)$ with
vanishing Liouville primitive. -/
theorem isExactLagrangianEmbedding_cylinderZeroSection :
    IsExactLagrangianEmbedding 𝓘(ℝ)
      (PaperLib.Symplectic.isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm
        (1 : ℝ)).isNondegenerate
      (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)) cylinderZeroSection (fun _ ↦ 0) :=
  (isExactLagrangianEmbedding_iff_of_isSmoothEmbedding isSmoothEmbedding_cylinderZeroSection).mpr
    isExactLagrangianMap_cylinderZeroSection

/-- **Exact vs. non-exact Lagrangian Floer separating theorem**:
1. On the Liouville cylinder $(S^1 \times \mathbb{R}, \sigma_{\mathrm{cyl}}, -\theta_1)$, the
   compact exact zero-section $S^1 \times \{0\}$ fails self-transversality unperturbed, while a
   compactly supported cosine Morse Hamiltonian achieves transverse intersection of cardinality at
   least $\sum_{i = 0}^{1} b_i(S^1; \mathbb{Z}/2) = 2$.
2. On $(\mathbb{R} \times \mathbb{R}, \omega_{\mathrm{std}}, \theta_{\mathrm{std}})$, the embedded
   unit circle $S^1$ is Lagrangian but admits *no* global primitive $h \colon S^1 \to \mathbb{R}$
   and is completely displaced from itself by a compactly supported Hamiltonian diffeomorphism. -/
theorem exact_cylinder_intersection_and_nonexact_circle_displacement :
    (IsLiouvilleCompletion cylinderSymplecticForm
        (-PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ))
        {z : AddCircle (1 : ℝ) × ℝ | z.2 ^ 2 ≤ 1} ∧
      ¬ AreTransverseMaps 𝓘(ℝ) 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))
          cylinderZeroSection cylinderZeroSection ∧
      totalBettiNumber (ZMod 2) (AddCircle (1 : ℝ)) 1 = 2 ∧
      ∃ φ : AddCircle (1 : ℝ) × ℝ → AddCircle (1 : ℝ) × ℝ,
        cylinderSymplecticForm.IsCompactlySupportedHamiltonianDiffeomorphism φ ∧
        AreTransverseMaps 𝓘(ℝ) 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))
          cylinderZeroSection (φ ∘ cylinderZeroSection) ∧
        (totalBettiNumber (ZMod 2) (AddCircle (1 : ℝ)) 1 : ℕ∞) ≤
          (Set.range cylinderZeroSection ∩ φ '' Set.range cylinderZeroSection).encard) ∧
    ((SymplecticForm.isSymplectic_constSmooth
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1)))).isNondegenerate.IsLagrangianMap
          𝓘(ℝ) unitCircleEmb ∧
      (∀ h : AddCircle (1 : ℝ) → ℝ,
        ¬ ((SymplecticForm.isSymplectic_constSmooth
          (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1)))).isNondegenerate
          |>.IsExactLagrangianMap 𝓘(ℝ)
            (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))).radialPrimitive
            unitCircleEmb h)) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        (stdSymplecticForm
          (V := EuclideanSpace ℝ (Fin 1))).constSmooth.IsCompactlySupportedHamiltonianDiffeomorphism
            ψ ∧
        Disjoint (Set.range unitCircleEmb) (ψ '' Set.range unitCircleEmb)) :=
  ⟨⟨isLiouvilleCompletion_cylinder,
    not_areTransverseMaps_cylinderZeroSection_self,
    totalBettiNumber_addCircle_zmod_two,
    exists_compactlySupportedHamiltonian_cylinder_morse_bound⟩,
   ⟨isLagrangianMap_unitCircleEmb,
    not_isExactLagrangianMap_unitCircleEmb,
    exists_compactlySupportedHamiltonian_displace_unitCircleEmb⟩⟩

end ConcreteLagrangianWitnesses

end PaperLib.Symplectic
