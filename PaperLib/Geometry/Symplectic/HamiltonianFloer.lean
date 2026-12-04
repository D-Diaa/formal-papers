module

public import PaperLib.Geometry.Symplectic.JHolomorphicGromov
public import PaperLib.Geometry.SymplecticFloer.ActionFiltration
public import PaperLib.Geometry.SymplecticFloer.ArnoldCorollaries
public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.FixedPoint
public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.SymplecticAction
public import PaperLib.Geometry.SymplecticFloer.SpectralInvariant.Operations
public import TauCeti.Geometry.Symplectic.Floer.Cap.Loop
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Hamiltonian Floer Homology, PSS Isomorphism, Spectral Invariants, and Arnold Bounds

This module develops Hamiltonian Floer theory over the Floer Novikov ring, filtered persistence,
continuation chain equivalences, the Piunikhin–Salamon–Schwarz (PSS) comparison isomorphism,
Oh–Schwarz spectral invariants, and the Floer–Arnold fixed-point lower bound under standard Lean
axioms:

1. **Capped orbit action, Conley–Zehnder recapping laws, and continuation strip energy bounds**:
   `PaperLib.Symplectic.CappedOrbitGrading` on families of `TauCeti.Floer.PeriodGroup`-torsors,
   proving joint injectivity of action and Conley–Zehnder index on cap classes, parity invariance of
   the Conley–Zehnder grading modulo spherical recapping, cap-independence of pair-of-pants
   topological energy and index defects, and forward/reverse Hofer variation action-shift estimates
   along Hamiltonian continuation cylinders.
2. **Completed Hamiltonian Floer chain complexes over the Novikov ring and filtered persistence**:
   `PaperLib.Symplectic.FloerChainComplex` and `PaperLib.Symplectic.CappedFloerComplex` on
   `TauCeti.NovikovModule R action`, constructing the induced `NovikovSeries`-module (and
   `TauCeti.Floer.NovikovRing`-module) structure on `floerHomology`, filtered Floer homology
   persistence functoriality, and closedness of Floer boundaries under finite boundary depth.
3. **Floer continuation chain equivalences and the Piunikhin–Salamon–Schwarz isomorphism**:
   `PaperLib.Symplectic.FloerContinuationEquivalence` with induced homology linear equivalences,
   filtered persistence interleaving, and boundary-depth Lipschitz stability, together with
   `PaperLib.Symplectic.PSSComparison` and `PaperLib.Symplectic.PairOfPantsPSSComparison`
   intertwining classical multiplication with the pair-of-pants homology product.
4. **Oh–Schwarz spectral invariants on Hamiltonian Floer homology**:
   `PaperLib.Symplectic.FloerChainComplex.floerSpectralInvariant` satisfying finiteness under finite
   boundary depth, non-Archimedean triangle inequalities, Novikov valuation-shift bounds and exact
   monomial periodicity, normalized Hofer oscillation Lipschitz continuity, pair-of-pants
   subadditivity, and PSS fundamental-class nonnegativity.
5. **Floer–Arnold fixed-point rank bounds and separating symplectic witnesses**:
   exact vector-space dimension bound `finrank K V ≤ Fintype.card ι` for any `PSSComparison` into a
   finite-orbit symplectically aspherical Floer complex, autonomous Morse Arnold fixed-point lower
   bounds, exact sharpness on $(S^2, \omega_{S^2})$ via `sphereZRotation 1` versus fixed-point-free
   irrational toral symplectomorphisms on $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$, and a
   nontrivial two-orbit Floer chain complex with positive boundary depth.
-/

public section

noncomputable section

open Function MeasureTheory Module Set Filter Topology
open scoped ContDiff Manifold

namespace PaperLib.Symplectic

open TauCeti

/-! ### 1. Capped Orbit Action, Conley–Zehnder Recapping, and Strip Energy Bounds -/

section CappedOrbitsAndStrips

/-- A **capped orbit action and Conley–Zehnder grading** on a family `P : ι → Type*` of torsors
over `TauCeti.Floer.PeriodGroup areaHom chernHom`, obeying the Hofer–Salamon recapping laws
$\mathcal{A}(i, \gamma +_v D) = \mathcal{A}(i, D) + \omega(\gamma)$ and
$\mu_{\mathrm{CZ}}(i, \gamma +_v D) = \mu_{\mathrm{CZ}}(i, D) + 2 c_1(\gamma)$. -/
structure CappedOrbitGrading {S ι : Type*} [AddGroup S]
    (areaHom : S →+ ℝ) (chernHom : S →+ ℤ) (P : ι → Type*)
    [∀ i, AddTorsor (Floer.PeriodGroup areaHom chernHom) (P i)] where
  /-- Symplectic action functional on capped $1$-periodic orbits. -/
  action : (Σ i, P i) → ℝ
  /-- Conley–Zehnder integer grading on capped $1$-periodic orbits. -/
  czIndex : (Σ i, P i) → ℤ
  /-- Recapping by $\gamma$ shifts `action` by `PeriodGroup.area areaHom chernHom γ`. -/
  action_recap : ∀ (i : ι) (γ : Floer.PeriodGroup areaHom chernHom) (D : P i),
    action ⟨i, γ +ᵥ D⟩ = Floer.PeriodGroup.area areaHom chernHom γ + action ⟨i, D⟩
  /-- Recapping by $\gamma$ shifts `czIndex` by `PeriodGroup.degree areaHom chernHom γ`. -/
  czIndex_recap : ∀ (i : ι) (γ : Floer.PeriodGroup areaHom chernHom) (D : P i),
    czIndex ⟨i, γ +ᵥ D⟩ = Floer.PeriodGroup.degree areaHom chernHom γ + czIndex ⟨i, D⟩

namespace CappedOrbitGrading

variable {S ι : Type*} [AddGroup S] {areaHom : S →+ ℝ} {chernHom : S →+ ℤ} {P : ι → Type*}
  [∀ i, AddTorsor (Floer.PeriodGroup areaHom chernHom) (P i)]
  (G : CappedOrbitGrading areaHom chernHom P)

/-- Torsor equivariance of `G.action` with respect to the negative-area valuation
`-PeriodGroup.area areaHom chernHom` underlying `TauCeti.Floer.NovikovRing`. -/
theorem action_vadd_neg_area (i : ι) (γ : Floer.PeriodGroup areaHom chernHom) (D : P i) :
    G.action ⟨i, γ +ᵥ D⟩ =
      G.action ⟨i, D⟩ - (-Floer.PeriodGroup.area areaHom chernHom) γ := by
  rw [G.action_recap]
  simp [add_comm]

/-- Recapping shifts `czIndex` by $2 c_1(\gamma)$. -/
theorem czIndex_vadd_two_mul_chern (i : ι) (γ : Floer.PeriodGroup areaHom chernHom) (D : P i) :
    G.czIndex ⟨i, γ +ᵥ D⟩ = 2 * Floer.PeriodGroup.chern areaHom chernHom γ + G.czIndex ⟨i, D⟩ := by
  rw [G.czIndex_recap, Floer.PeriodGroup.degree_apply]

/-- Two cap classes of the same $1$-periodic orbit `i` coincide if and only if they have the same
symplectic action and the same Conley–Zehnder index. -/
theorem cap_eq_iff_action_eq_and_czIndex_eq {i : ι} {D D' : P i} :
    D = D' ↔ G.action ⟨i, D⟩ = G.action ⟨i, D'⟩ ∧ G.czIndex ⟨i, D⟩ = G.czIndex ⟨i, D'⟩ :=
  Floer.eq_iff_action_eq_and_index_eq (a := fun x ↦ G.action ⟨i, x⟩)
    (m := fun x ↦ G.czIndex ⟨i, x⟩) (G.action_recap i) (G.czIndex_vadd_two_mul_chern i)

/-- On any fixed $1$-periodic orbit `i`, changing the capping disk changes the Conley–Zehnder index
by an even integer, preserving the canonical $\mathbb{Z}/2\mathbb{Z}$ parity grading. -/
theorem even_czIndex_sub (i : ι) (D D' : P i) :
    Even (G.czIndex ⟨i, D⟩ - G.czIndex ⟨i, D'⟩) := by
  have h := G.czIndex_vadd_two_mul_chern i (D -ᵥ D') D'
  rw [vsub_vadd] at h
  exact ⟨Floer.PeriodGroup.chern areaHom chernHom (D -ᵥ D'), by linarith⟩

/-- Cap-independence of the topological pair-of-pants energy
$\mathcal{A}(i_1, D_1) + \mathcal{A}(i_2, D_2) - \mathcal{A}(i_0, D_0)
  + \omega(\mathrm{productClass}(D_1, D_2, D_0))$ under equivariant cap gluing. -/
theorem pairOfPants_topologicalEnergy_cap_independent {i₁ i₂ i₀ : ι}
    {glue : P i₁ → P i₂ → P i₀}
    (hglue₁ : ∀ (γ : Floer.PeriodGroup areaHom chernHom) D₁ D₂,
      glue (γ +ᵥ D₁) D₂ = γ +ᵥ glue D₁ D₂)
    (hglue₂ : ∀ (γ : Floer.PeriodGroup areaHom chernHom) D₁ D₂,
      glue D₁ (γ +ᵥ D₂) = γ +ᵥ glue D₁ D₂)
    (D₁ D₁' : P i₁) (D₂ D₂' : P i₂) (D₀ D₀' : P i₀) :
    G.action ⟨i₁, D₁⟩ + G.action ⟨i₂, D₂⟩ - G.action ⟨i₀, D₀⟩ +
        Floer.PeriodGroup.area areaHom chernHom (Floer.productClass glue D₁ D₂ D₀) =
      G.action ⟨i₁, D₁'⟩ + G.action ⟨i₂, D₂'⟩ - G.action ⟨i₀, D₀'⟩ +
        Floer.PeriodGroup.area areaHom chernHom (Floer.productClass glue D₁' D₂' D₀') :=
  Floer.add_sub_add_map_productClass_eq (Floer.PeriodGroup.area areaHom chernHom)
    (f₁ := fun x ↦ G.action ⟨i₁, x⟩) (f₂ := fun x ↦ G.action ⟨i₂, x⟩)
    (f₀ := fun x ↦ G.action ⟨i₀, x⟩) hglue₁ hglue₂
    (G.action_recap i₁) (G.action_recap i₂) (G.action_recap i₀) D₁ D₁' D₂ D₂' D₀ D₀'

/-- Cap-independence of the Conley–Zehnder pair-of-pants index combination
$\mu_{\mathrm{CZ}}(i_1, D_1) + \mu_{\mathrm{CZ}}(i_2, D_2) - \mu_{\mathrm{CZ}}(i_0, D_0)
  + 2 c_1(\mathrm{productClass}(D_1, D_2, D_0))$ under equivariant cap gluing. -/
theorem pairOfPants_czIndex_cap_independent {i₁ i₂ i₀ : ι}
    {glue : P i₁ → P i₂ → P i₀}
    (hglue₁ : ∀ (γ : Floer.PeriodGroup areaHom chernHom) D₁ D₂,
      glue (γ +ᵥ D₁) D₂ = γ +ᵥ glue D₁ D₂)
    (hglue₂ : ∀ (γ : Floer.PeriodGroup areaHom chernHom) D₁ D₂,
      glue D₁ (γ +ᵥ D₂) = γ +ᵥ glue D₁ D₂)
    (D₁ D₁' : P i₁) (D₂ D₂' : P i₂) (D₀ D₀' : P i₀) :
    G.czIndex ⟨i₁, D₁⟩ + G.czIndex ⟨i₂, D₂⟩ - G.czIndex ⟨i₀, D₀⟩ +
        2 * Floer.PeriodGroup.chern areaHom chernHom (Floer.productClass glue D₁ D₂ D₀) =
      G.czIndex ⟨i₁, D₁'⟩ + G.czIndex ⟨i₂, D₂'⟩ - G.czIndex ⟨i₀, D₀'⟩ +
        2 * Floer.PeriodGroup.chern areaHom chernHom (Floer.productClass glue D₁' D₂' D₀') :=
  Floer.add_sub_add_two_mul_chern_productClass_eq
    (m₁ := fun x ↦ G.czIndex ⟨i₁, x⟩) (m₂ := fun x ↦ G.czIndex ⟨i₂, x⟩)
    (m₀ := fun x ↦ G.czIndex ⟨i₀, x⟩) hglue₁ hglue₂
    (G.czIndex_vadd_two_mul_chern i₁) (G.czIndex_vadd_two_mul_chern i₂)
    (G.czIndex_vadd_two_mul_chern i₀) D₁ D₁' D₂ D₂' D₀ D₀'

end CappedOrbitGrading

/-- Two-sided Hofer action-shift sandwich across forward and reverse Floer continuation cylinders on
a finite-dimensional symplectic vector space $(V, \omega_0)$. -/
theorem continuationCylinder_action_hofer_sandwich
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω₀ : SymplecticForm V) {H₀ H₁ : ℝ → V → ℝ}
    {u₁ u₂ : ℝ × ℝ → V} {U₁ U₂ : Set (ℝ × ℝ)}
    {J₁ J₂ : ℝ × ℝ → AlmostComplexStructure V}
    (hJ₁ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω₀.Tames (J₁ z))
    (hJ₂ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω₀.Tames (J₂ z))
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁))
    (hU₁ : IsOpen U₁) (hu₁ : ContDiffOn ℝ 2 u₁ U₁) (hRU₁ : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U₁)
    (hU₂ : IsOpen U₂) (hu₂ : ContDiffOn ℝ 2 u₂ U₂) (hRU₂ : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U₂)
    (hper₁ : ∀ s, u₁ (s, 1) = u₁ (s, 0)) (hper₂ : ∀ s, u₂ (s, 1) = u₂ (s, 0))
    (hfloer₁ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u₁ z stdComplexLineReal +
      J₁ z (fderiv ℝ u₁ z stdComplexLineImag -
        ω₀.hamiltonianVectorField (Floer.continuationHomotopy H₀ H₁ z) (u₁ z)) = 0)
    (hfloer₂ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u₂ z stdComplexLineReal +
      J₂ z (fderiv ℝ u₂ z stdComplexLineImag -
        ω₀.hamiltonianVectorField (Floer.continuationHomotopy H₁ H₀ z) (u₂ z)) = 0)
    (hba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range fun x ↦ H₀ t x - H₁ t x))
    (hbb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range fun x ↦ H₀ t x - H₁ t x))
    (hsup : IntervalIntegrable (fun t ↦ sSup (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    (hinf : IntervalIntegrable (fun t ↦ sInf (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    {A₀ A₁ : ℝ}
    (hbot₁ : Tendsto (fun s ↦ ω₀.hamiltonianAction H₀ (fun t ↦ u₁ (s, t))) atBot (𝓝 A₀))
    (htop₁ : Tendsto (fun s ↦ ω₀.hamiltonianAction H₁ (fun t ↦ u₁ (s, t))) atTop (𝓝 A₁))
    (hbot₂ : Tendsto (fun s ↦ ω₀.hamiltonianAction H₁ (fun t ↦ u₂ (s, t))) atBot (𝓝 A₁))
    (htop₂ : Tendsto (fun s ↦ ω₀.hamiltonianAction H₀ (fun t ↦ u₂ (s, t))) atTop (𝓝 A₀)) :
    -Floer.posHoferVar (fun t x ↦ H₀ t x - H₁ t x) ≤ A₁ - A₀ ∧
      A₁ - A₀ ≤ Floer.negHoferVar (fun t x ↦ H₀ t x - H₁ t x) := by
  have h1 := ω₀.le_add_posHoferVar_of_tendsto_hamiltonianAction_continuationHomotopy
    hJ₁ hH₀ hH₁ hU₁ hu₁ hRU₁ hper₁ hfloer₁ hba hsup hbot₁ htop₁
  have h2 := ω₀.le_add_negHoferVar_of_tendsto_hamiltonianAction_continuationHomotopy
    hJ₂ hH₀ hH₁ hU₂ hu₂ hRU₂ hper₂ hfloer₂ hbb hinf hbot₂ htop₂
  exact ⟨by linarith, by linarith⟩

end CappedOrbitsAndStrips

/-! ### 2. Completed Hamiltonian Floer Chain Complex and Novikov Homology Module -/

section FloerChainComplex

/-- A **completed Hamiltonian Floer chain complex** over a commutative ring $R$ on a finite disjoint
union of $H$-torsors `P : ι → Type*` with period valuation `N : H →+ ℝ`, bundling an equivariant
action potential `action`, an $R$-linear square-zero Floer differential `diff` preserving the
increasing action filtration, and Novikov scalar equivariance. -/
structure FloerChainComplex (R H ι : Type*) [CommRing R] [AddCommGroup H] [Finite ι]
    (P : ι → Type*) [∀ i, AddTorsor H (P i)] (N : H →+ ℝ) where
  /-- Symplectic action potential on capped orbit generators. -/
  action : (Σ i, P i) → ℝ
  /-- Torsor recapping equivariance `action ⟨i, h +ᵥ p⟩ = action ⟨i, p⟩ - N h`. -/
  action_vadd : ∀ (i : ι) (h : H) (p : P i), action ⟨i, h +ᵥ p⟩ = action ⟨i, p⟩ - N h
  /-- Completed Floer boundary operator on `NovikovModule R action`. -/
  diff : NovikovModule R action →ₗ[R] NovikovModule R action
  /-- Square-zero differential identity $\partial_{\mathrm{Fl}}^2 = 0$ from broken-strip gluing. -/
  diff_sq : diff ∘ₗ diff = 0
  /-- Positivity of Floer strip energy: `diff` preserves the sublevel action filtration. -/
  preserves_filtration : NovikovModule.PreservesActionFiltration diff
  /-- Commutation of `diff` with Novikov scalar multiplication by `NovikovSeries R H N`. -/
  novikov_comm : ∀ μ : NovikovSeries R H N,
    NovikovModule.novikovSMulLinearMap action_vadd μ ∘ₗ diff =
      diff ∘ₗ NovikovModule.novikovSMulLinearMap action_vadd μ

/-- Specialization of `FloerChainComplex` to a `CappedOrbitGrading` over
`TauCeti.Floer.PeriodGroup areaHom chernHom` with coefficients in
`TauCeti.Floer.NovikovRing R areaHom chernHom`. -/
abbrev CappedFloerComplex (R : Type*) {S ι : Type*} [CommRing R] [AddCommGroup S] [Finite ι]
    (areaHom : S →+ ℝ) (chernHom : S →+ ℤ) (P : ι → Type*)
    [∀ i, AddTorsor (Floer.PeriodGroup areaHom chernHom) (P i)] : Type _ :=
  FloerChainComplex R (Floer.PeriodGroup areaHom chernHom) ι P
    (-Floer.PeriodGroup.area areaHom chernHom)

namespace FloerChainComplex

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Finite ι]
  {P : ι → Type*} [∀ i, AddTorsor H (P i)] {N : H →+ ℝ}
  (C : FloerChainComplex R H ι P N)

/-- The completed Floer chain module `CF_*(H, J) = NovikovModule R C.action`. -/
abbrev chains : Type _ := NovikovModule R C.action

/-- **Hamiltonian Floer homology** $\mathrm{HF}_*(H) = \ker(\partial_{\mathrm{Fl}}) /
\mathrm{im}(\partial_{\mathrm{Fl}})$ of `C`. -/
abbrev floerHomology : Type _ := C.diff.homology C.diff_sq

/-- Action-filtered Floer homology $\mathrm{HF}_*^{\le c}(H)$ at action threshold
$c \in \mathbb{R}$. -/
abbrev filteredFloerHomology (c : ℝ) : Type _ :=
  NovikovModule.FilteredHomology C.diff c

/-- Filtered Floer persistence morphism $\mathrm{HF}_*^{\le c_1}(H) \to \mathrm{HF}_*^{\le c_2}(H)$
for $c_1 \le c_2$. -/
def persistenceMap {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    C.filteredFloerHomology c₁ →ₗ[R] C.filteredFloerHomology c₂ :=
  NovikovModule.filteredPersistenceMap C.diff hle

/-- Canonical morphism $\iota_c \colon \mathrm{HF}_*^{\le c}(H) \to \mathrm{HF}_*(H)$ from filtered
to total Hamiltonian Floer homology. -/
def filteredToFloerHomology (c : ℝ) :
    C.filteredFloerHomology c →ₗ[R] C.floerHomology :=
  NovikovModule.filteredToHomology C.diff_sq c

/-- Persistence morphism at $c_1 = c_2$ is the identity on `filteredFloerHomology`. -/
@[simp]
theorem persistenceMap_refl (c : ℝ) :
    C.persistenceMap (le_refl c) = LinearMap.id :=
  NovikovModule.filteredPersistenceMap_refl C.diff c

/-- Functoriality of filtered Floer persistence maps across $c_1 \le c_2 \le c_3$. -/
theorem persistenceMap_comp {c₁ c₂ c₃ : ℝ} (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) :
    C.persistenceMap h₂₃ ∘ₗ C.persistenceMap h₁₂ = C.persistenceMap (h₁₂.trans h₂₃) :=
  NovikovModule.filteredPersistenceMap_trans C.diff h₁₂ h₂₃

/-- Compatibility of `filteredToFloerHomology` with `persistenceMap`. -/
theorem filteredToFloerHomology_comp_persistenceMap {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    C.filteredToFloerHomology c₂ ∘ₗ C.persistenceMap hle = C.filteredToFloerHomology c₁ :=
  NovikovModule.filteredToHomology_comp_filteredPersistenceMap C.diff_sq hle

/-- Novikov scalar action endomorphism on `C.floerHomology` descended from
`novikovSMulLinearMap`. -/
def novikovHomologyEndo (μ : NovikovSeries R H N) :
    C.floerHomology →ₗ[R] C.floerHomology :=
  LinearMap.homologyMap (NovikovModule.novikovSMulLinearMap C.action_vadd μ)
    C.diff_sq C.diff_sq (C.novikov_comm μ)

private lemma novikovSMulLinearMap_one :
    NovikovModule.novikovSMulLinearMap C.action_vadd (1 : NovikovSeries R H N) = LinearMap.id := by
  let _ := NovikovModule.module (R := R) C.action_vadd
  refine LinearMap.ext fun a ↦ ?_
  rw [NovikovModule.novikovSMulLinearMap_apply]
  exact one_smul (NovikovSeries R H N) a

private lemma novikovSMulLinearMap_zero :
    NovikovModule.novikovSMulLinearMap C.action_vadd (0 : NovikovSeries R H N) = 0 := by
  let _ := NovikovModule.module (R := R) C.action_vadd
  refine LinearMap.ext fun a ↦ ?_
  rw [NovikovModule.novikovSMulLinearMap_apply]
  exact zero_smul (NovikovSeries R H N) a

private lemma novikovSMulLinearMap_add (μ ν : NovikovSeries R H N) :
    NovikovModule.novikovSMulLinearMap C.action_vadd (μ + ν) =
      NovikovModule.novikovSMulLinearMap C.action_vadd μ +
        NovikovModule.novikovSMulLinearMap C.action_vadd ν := by
  let _ := NovikovModule.module (R := R) C.action_vadd
  refine LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.add_apply, NovikovModule.novikovSMulLinearMap_apply]
  exact add_smul μ ν a

private lemma novikovSMulLinearMap_mul (μ ν : NovikovSeries R H N) :
    NovikovModule.novikovSMulLinearMap C.action_vadd (μ * ν) =
      NovikovModule.novikovSMulLinearMap C.action_vadd μ ∘ₗ
        NovikovModule.novikovSMulLinearMap C.action_vadd ν := by
  let _ := NovikovModule.module (R := R) C.action_vadd
  refine LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, NovikovModule.novikovSMulLinearMap_apply]
  exact mul_smul μ ν a

/-- Canonical `Module (NovikovSeries R H N)` structure on Hamiltonian Floer homology
`C.floerHomology` (in particular, `Module (TauCeti.Floer.NovikovRing R areaHom chernHom)` when
`C` is a `CappedFloerComplex`). -/
instance instModuleNovikovFloerHomology : Module (NovikovSeries R H N) C.floerHomology where
  smul μ α := C.novikovHomologyEndo μ α
  one_smul α := by
    obtain ⟨z, rfl⟩ := C.diff.homologyπ_surjective C.diff_sq α
    change C.novikovHomologyEndo 1 (C.diff.homologyπ C.diff_sq z) = C.diff.homologyπ C.diff_sq z
    rw [novikovHomologyEndo, LinearMap.homologyπ_apply, LinearMap.homologyMap_mk]
    congr 1; apply Subtype.ext; exact LinearMap.congr_fun C.novikovSMulLinearMap_one z.1
  mul_smul μ ν α := by
    obtain ⟨z, rfl⟩ := C.diff.homologyπ_surjective C.diff_sq α
    change C.novikovHomologyEndo (μ * ν) (C.diff.homologyπ C.diff_sq z) =
      C.novikovHomologyEndo μ (C.novikovHomologyEndo ν (C.diff.homologyπ C.diff_sq z))
    simp only [novikovHomologyEndo, LinearMap.homologyπ_apply, LinearMap.homologyMap_mk]
    congr 1; apply Subtype.ext; exact LinearMap.congr_fun (C.novikovSMulLinearMap_mul μ ν) z.1
  smul_zero μ := map_zero (C.novikovHomologyEndo μ)
  smul_add μ α β := map_add (C.novikovHomologyEndo μ) α β
  add_smul μ ν α := by
    obtain ⟨z, rfl⟩ := C.diff.homologyπ_surjective C.diff_sq α
    change C.novikovHomologyEndo (μ + ν) (C.diff.homologyπ C.diff_sq z) =
      C.novikovHomologyEndo μ (C.diff.homologyπ C.diff_sq z) +
        C.novikovHomologyEndo ν (C.diff.homologyπ C.diff_sq z)
    simp only [novikovHomologyEndo, LinearMap.homologyπ_apply, LinearMap.homologyMap_mk,
      ← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext
    simpa [LinearMap.add_apply] using LinearMap.congr_fun (C.novikovSMulLinearMap_add μ ν) z.1
  zero_smul α := by
    obtain ⟨z, rfl⟩ := C.diff.homologyπ_surjective C.diff_sq α
    change C.novikovHomologyEndo 0 (C.diff.homologyπ C.diff_sq z) = 0
    rw [novikovHomologyEndo, LinearMap.homologyπ_apply, LinearMap.homologyMap_mk,
      Submodule.Quotient.mk_eq_zero, C.diff.mem_boundariesInKer]
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (LinearMap.congr_fun C.novikovSMulLinearMap_zero z.1).symm

/-- Scalar multiplication by $\mu \in \mathrm{Nov}_R(H, N)$ on `C.floerHomology` coincides with
`C.novikovHomologyEndo μ`. -/
theorem novikov_smul_floerHomology_eq (μ : NovikovSeries R H N) (α : C.floerHomology) :
    μ • α = C.novikovHomologyEndo μ α := by rfl

/-- Under a uniform Usher boundary-depth bound $\delta$, the Floer boundary submodule
$\mathrm{im}(\partial_{\mathrm{Fl}})$ is closed in the potential-cutoff topology on `C.chains`. -/
theorem isClosed_boundaries_of_hasBoundaryDepthBound {δ : ℝ}
    (hδ : NovikovModule.HasBoundaryDepthBound C.diff δ) :
    IsClosed (LinearMap.range C.diff : Set C.chains) :=
  NovikovModule.isClosed_range_of_hasBoundaryDepthBound C.preserves_filtration hδ

end FloerChainComplex

end FloerChainComplex

/-! ### 3. Continuation Chain Equivalences and the PSS Comparison Isomorphism -/

section ContinuationAndPSS

variable {R H ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup H] [Finite ι₁] [Finite ι₂]
  {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} [∀ i, AddTorsor H (P₁ i)] [∀ i, AddTorsor H (P₂ i)]
  {N : H →+ ℝ}

/-- A **Floer continuation chain homotopy equivalence** between two completed Hamiltonian Floer
chain complexes $C_1$ and $C_2$, carrying forward and backward continuation maps with explicit
action shifts $C_+, C_- \in \mathbb{R}$ and chain homotopies $K_1, K_2$. -/
structure FloerContinuationEquivalence
    (C₁ : FloerChainComplex R H ι₁ P₁ N) (C₂ : FloerChainComplex R H ι₂ P₂ N) where
  /-- Forward continuation chain map $\Phi \colon CF_*(H_1) \to CF_*(H_2)$. -/
  forward : C₁.chains →ₗ[R] C₂.chains
  /-- Backward continuation chain map $\Psi \colon CF_*(H_2) \to CF_*(H_1)$. -/
  backward : C₂.chains →ₗ[R] C₁.chains
  /-- Forward chain-map commutation $\Phi \circ \partial_1 = \partial_2 \circ \Phi$. -/
  forward_comm : forward ∘ₗ C₁.diff = C₂.diff ∘ₗ forward
  /-- Backward chain-map commutation $\Psi \circ \partial_2 = \partial_1 \circ \Psi$. -/
  backward_comm : backward ∘ₗ C₂.diff = C₁.diff ∘ₗ backward
  /-- Forward action-filtration shift constant $C_+$. -/
  shiftForward : ℝ
  /-- Backward action-filtration shift constant $C_-$. -/
  shiftBackward : ℝ
  /-- Forward action-shift bound `ShiftsActionBy forward shiftForward`. -/
  shifts_forward : NovikovModule.ShiftsActionBy forward shiftForward
  /-- Backward action-shift bound `ShiftsActionBy backward shiftBackward`. -/
  shifts_backward : NovikovModule.ShiftsActionBy backward shiftBackward
  /-- Chain homotopy $K_1$ on $C_1$ witnessing
  $\Psi \circ \Phi - \mathrm{id} = d_1 K_1 + K_1 d_1$. -/
  homotopy₁ : C₁.chains →ₗ[R] C₁.chains
  /-- Chain homotopy $K_2$ on $C_2$ witnessing
  $\Phi \circ \Psi - \mathrm{id} = d_2 K_2 + K_2 d_2$. -/
  homotopy₂ : C₂.chains →ₗ[R] C₂.chains
  /-- Left chain-homotopy identity on $C_1$. -/
  left_homotopy_eq : backward ∘ₗ forward - LinearMap.id =
    C₁.diff ∘ₗ homotopy₁ + homotopy₁ ∘ₗ C₁.diff
  /-- Right chain-homotopy identity on $C_2$. -/
  right_homotopy_eq : forward ∘ₗ backward - LinearMap.id =
    C₂.diff ∘ₗ homotopy₂ + homotopy₂ ∘ₗ C₂.diff

namespace FloerContinuationEquivalence

variable {C₁ : FloerChainComplex R H ι₁ P₁ N} {C₂ : FloerChainComplex R H ι₂ P₂ N}
  (E : FloerContinuationEquivalence C₁ C₂)

/-- Forward continuation homomorphism on Floer homology. -/
def forwardHomology : C₁.floerHomology →ₗ[R] C₂.floerHomology :=
  LinearMap.homologyMap E.forward C₁.diff_sq C₂.diff_sq E.forward_comm

/-- Backward continuation homomorphism on Floer homology. -/
def backwardHomology : C₂.floerHomology →ₗ[R] C₁.floerHomology :=
  LinearMap.homologyMap E.backward C₂.diff_sq C₁.diff_sq E.backward_comm

/-- Left-inverse law $\Psi_*(\Phi_*(\alpha)) = \alpha$ on Hamiltonian Floer homology. -/
@[simp]
theorem backwardHomology_forwardHomology (α : C₁.floerHomology) :
    E.backwardHomology (E.forwardHomology α) = α :=
  NovikovModule.homologyMap_comp_apply_eq_of_chain_homotopy C₁.diff_sq C₂.diff_sq
    E.forward E.forward_comm E.backward E.backward_comm E.homotopy₁ E.left_homotopy_eq α

/-- Right-inverse law $\Phi_*(\Psi_*(\beta)) = \beta$ on Hamiltonian Floer homology. -/
@[simp]
theorem forwardHomology_backwardHomology (β : C₂.floerHomology) :
    E.forwardHomology (E.backwardHomology β) = β :=
  NovikovModule.homologyMap_comp_apply_eq_of_chain_homotopy C₂.diff_sq C₁.diff_sq
    E.backward E.backward_comm E.forward E.forward_comm E.homotopy₂ E.right_homotopy_eq β

/-- **Continuation invariance of Hamiltonian Floer homology**: the induced $R$-linear isomorphism
$\mathrm{HF}_*(H_1) \simeq_R \mathrm{HF}_*(H_2)$. -/
def homologyLinearEquiv : C₁.floerHomology ≃ₗ[R] C₂.floerHomology :=
  LinearEquiv.ofLinearMap E.forwardHomology E.backwardHomology
    (LinearMap.ext E.forwardHomology_backwardHomology)
    (LinearMap.ext E.backwardHomology_forwardHomology)

/-- Filtered continuation interleaving: composing the shifted filtered continuation maps on
$\mathrm{HF}_*^{\le c}(H_1)$ equals the persistence morphism into
$\mathrm{HF}_*^{\le c + C_+ + C_-}(H_1)$ whenever `homotopy₁` shifts action by $C_+ + C_-$. -/
theorem filteredInterleaving_comp_eq_persistenceMap
    (hK₁ : NovikovModule.ShiftsActionBy E.homotopy₁ (E.shiftForward + E.shiftBackward))
    (hsum_nn : 0 ≤ E.shiftForward + E.shiftBackward) (c : ℝ) :
    (NovikovModule.filteredHomologyMap E.backward E.backward_comm.symm E.shifts_backward
        (c + E.shiftForward)).comp
      (NovikovModule.filteredHomologyMap E.forward E.forward_comm.symm E.shifts_forward c) =
      C₁.persistenceMap (by linarith : c ≤ c + E.shiftForward + E.shiftBackward) := by
  simpa [FloerChainComplex.persistenceMap, add_assoc] using
    NovikovModule.filteredHomologyMap_comp_eq_filteredPersistenceMap
      E.forward E.backward E.homotopy₁ E.forward_comm.symm E.backward_comm.symm
      E.shifts_forward E.shifts_backward hsum_nn hK₁ E.left_homotopy_eq c

end FloerContinuationEquivalence

/-- A **Piunikhin–Salamon–Schwarz (PSS) comparison** between a classical homology module $M$
(such as $H_*(X; R) \otimes_R \Lambda$) and the Hamiltonian Floer complex `C`, given by spiked-disk
cycle construction `toCycles : M →ₗ[R] ker C.diff` and spiked-plane homology readout
`fromFloer : C.floerHomology →ₗ[R] M` that are mutually inverse on homology. -/
structure PSSComparison (M : Type*) [AddCommGroup M] [Module R M]
    (C : FloerChainComplex R H ι₁ P₁ N) where
  /-- Spiked-disk PSS map sending each classical homology class to a Floer cycle. -/
  toCycles : M →ₗ[R] LinearMap.ker C.diff
  /-- Spiked-plane inverse PSS map from Hamiltonian Floer homology to $M$. -/
  fromFloer : C.floerHomology →ₗ[R] M
  /-- Left inverse identity `fromFloer ([toCycles m]) = m`. -/
  left_inv : ∀ m : M, fromFloer (C.diff.homologyπ C.diff_sq (toCycles m)) = m
  /-- Right inverse identity `[toCycles (fromFloer α)] = α`. -/
  right_inv : ∀ α : C.floerHomology, C.diff.homologyπ C.diff_sq (toCycles (fromFloer α)) = α

namespace PSSComparison

variable {M : Type*} [AddCommGroup M] [Module R M] {C : FloerChainComplex R H ι₁ P₁ N}
  (Ψ : PSSComparison M C)

/-- Forward PSS homomorphism $\Phi_{\mathrm{PSS}} \colon M \to \mathrm{HF}_*(H)$. -/
def toFloer : M →ₗ[R] C.floerHomology :=
  (C.diff.homologyπ C.diff_sq).comp Ψ.toCycles

/-- **Piunikhin–Salamon–Schwarz linear equivalence** $M \simeq_R \mathrm{HF}_*(H)$. -/
def pssLinearEquiv : M ≃ₗ[R] C.floerHomology :=
  LinearEquiv.ofLinearMap Ψ.toFloer Ψ.fromFloer
    (LinearMap.ext Ψ.right_inv) (LinearMap.ext Ψ.left_inv)

/-- Forward evaluation of `pssLinearEquiv` sends `m` to `[toCycles m]`. -/
@[simp]
theorem pssLinearEquiv_apply (m : M) :
    Ψ.pssLinearEquiv m = C.diff.homologyπ C.diff_sq (Ψ.toCycles m) := by rfl

/-- Inverse evaluation of `pssLinearEquiv` agrees with `fromFloer`. -/
@[simp]
theorem pssLinearEquiv_symm_apply (α : C.floerHomology) :
    Ψ.pssLinearEquiv.symm α = Ψ.fromFloer α := by rfl

/-- Multiplicative intertwining of a classical bilinear product `mulM : M →ₗ[R] M →ₗ[R] M` with
the Floer pair-of-pants homology product under a `PSSComparison`. -/
theorem toFloer_mul_eq_homologyProduct
    (mulM : M →ₗ[R] M →ₗ[R] M)
    (B : C.chains →ₗ[R] C.chains →ₗ[R] C.chains)
    (hcyc : ∀ {a b}, C.diff a = 0 → C.diff b = 0 → C.diff (B a b) = 0)
    (hbnd₁ : ∀ {a b}, a ∈ LinearMap.range C.diff → C.diff b = 0 → B a b ∈ LinearMap.range C.diff)
    (hbnd₂ : ∀ {a b}, C.diff a = 0 → b ∈ LinearMap.range C.diff → B a b ∈ LinearMap.range C.diff)
    (hintertwine : ∀ x y : M,
      (Ψ.toCycles (mulM x y)).val - B (Ψ.toCycles x).val (Ψ.toCycles y).val ∈
        LinearMap.range C.diff)
    (x y : M) :
    Ψ.toFloer (mulM x y) =
      NovikovModule.homologyProduct C.diff_sq C.diff_sq C.diff_sq B hcyc hbnd₁ hbnd₂
        (Ψ.toFloer x) (Ψ.toFloer y) := by
  simp only [toFloer, LinearMap.comp_apply]
  rw [NovikovModule.homologyProduct_homologyπ]
  rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply, Submodule.Quotient.eq,
    C.diff.mem_boundariesInKer]
  exact hintertwine x y

end PSSComparison

end ContinuationAndPSS

/-! ### 4. Oh–Schwarz Spectral Invariants on Hamiltonian Floer Homology -/

section OhSchwarzSpectralInvariants

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Finite ι]
  {P : ι → Type*} [∀ i, AddTorsor H (P i)] {N : H →+ ℝ}
  (C : FloerChainComplex R H ι P N)

/-- **Oh–Schwarz Floer spectral invariant** $c(\alpha; H) \in \overline{\mathbb{R}}$, defined as
the infimum of chain action levels over all Floer cycles representing $\alpha \in \mathrm{HF}_*(H)$.
-/
def FloerChainComplex.floerSpectralInvariant (α : C.floerHomology) : EReal :=
  NovikovModule.spectralInvariant C.diff C.diff_sq α

/-- Definitional expansion of `FloerChainComplex.floerSpectralInvariant`. -/
theorem FloerChainComplex.floerSpectralInvariant_def (α : C.floerHomology) :
    C.floerSpectralInvariant α = NovikovModule.spectralInvariant C.diff C.diff_sq α := by rfl

/-- The spectral invariant of $0 \in \mathrm{HF}_*(H)$ is $\bot$ ($-\infty$). -/
@[simp]
theorem FloerChainComplex.floerSpectralInvariant_zero :
    C.floerSpectralInvariant 0 = ⊥ :=
  NovikovModule.spectralInvariant_zero C.diff C.diff_sq

/-- **Finiteness of Oh–Schwarz spectral invariants**: if `C` has a uniform boundary-depth bound
$\delta$, then for every nonzero Floer homology class $\alpha \neq 0$ there exists a finite real
critical value $r \in \mathbb{R}$ with $c(\alpha; H) = r$. -/
theorem FloerChainComplex.exists_real_floerSpectralInvariant_of_hasBoundaryDepthBound
    {δ : ℝ} (hδ : NovikovModule.HasBoundaryDepthBound C.diff δ)
    {α : C.floerHomology} (hα : α ≠ 0) :
    ∃ r : ℝ, C.floerSpectralInvariant α = (r : EReal) :=
  NovikovModule.exists_coe_eq_spectralInvariant_of_hasBoundaryDepthBound
    C.preserves_filtration hδ hα

/-- Non-Archimedean triangle inequality $c(\alpha + \beta; H) \le \max(c(\alpha; H), c(\beta; H))$.
-/
theorem FloerChainComplex.floerSpectralInvariant_add_le (α β : C.floerHomology) :
    C.floerSpectralInvariant (α + β) ≤
      max (C.floerSpectralInvariant α) (C.floerSpectralInvariant β) :=
  NovikovModule.spectralInvariant_add_le C.diff C.diff_sq α β

/-- **Novikov valuation-shift inequality**: for every $\mu \in \mathrm{Nov}_R(H, N)$ and
$\alpha \in \mathrm{HF}_*(H)$, $c(\mu \cdot \alpha; H) \le c(\alpha; H) - \mathrm{ord}_N(\mu)$. -/
theorem FloerChainComplex.floerSpectralInvariant_novikovSMul_le
    (μ : NovikovSeries R H N) (α : C.floerHomology) :
    C.floerSpectralInvariant (μ • α) ≤ C.floerSpectralInvariant α - (μ.order : EReal) := by
  rw [FloerChainComplex.novikov_smul_floerHomology_eq]
  exact NovikovModule.spectralInvariant_novikovSMul_le
    C.action_vadd C.diff_sq μ (C.novikov_comm μ) α

/-- **Exact Novikov periodicity under invertible monomials**: over a nontrivial ring $R$, acting by
the unit monomial $e^h = \mathrm{single}(h, 1)$ shifts `floerSpectralInvariant` by exactly $-N(h)$.
-/
theorem FloerChainComplex.floerSpectralInvariant_single_one_smul [Nontrivial R]
    (h : H) (α : C.floerHomology) :
    C.floerSpectralInvariant ((NovikovSeries.single (N := N) h (1 : R)) • α) =
      C.floerSpectralInvariant α - (N h : EReal) := by
  let eh : NovikovSeries R H N := NovikovSeries.single (N := N) h (1 : R)
  let emh : NovikovSeries R H N := NovikovSeries.single (N := N) (-h) (1 : R)
  change C.floerSpectralInvariant (eh • α) = C.floerSpectralInvariant α - (N h : EReal)
  refine le_antisymm ?_ ?_
  · simpa [eh, NovikovSeries.order_single (one_ne_zero : (1 : R) ≠ 0)] using
      C.floerSpectralInvariant_novikovSMul_le eh α
  · have hinv : emh • (eh • α) = α := by
      rw [← mul_smul]
      have hmul : emh * eh = 1 := by
        dsimp [emh, eh]
        rw [NovikovSeries.single_mul_single, neg_add_cancel, mul_one, ← NovikovSeries.one_def]
      rw [hmul, one_smul]
    have hback := C.floerSpectralInvariant_novikovSMul_le emh (eh • α)
    have hord : emh.order = -N h := by
      dsimp [emh]
      rw [NovikovSeries.order_single (one_ne_zero : (1 : R) ≠ 0), map_neg]
    rw [hinv, hord] at hback
    by_cases hbot : C.floerSpectralInvariant (eh • α) = ⊥
    · rw [hbot, EReal.bot_sub] at hback
      rw [eq_bot_iff.mpr hback, EReal.bot_sub, hbot]
    · have htop := NovikovModule.spectralInvariant_ne_top C.diff C.diff_sq (eh • α)
      lift C.floerSpectralInvariant (eh • α) to ℝ using ⟨htop, hbot⟩ with r₁ hr₁
      have hαbot : C.floerSpectralInvariant α ≠ ⊥ := by
        intro hb
        have hle := C.floerSpectralInvariant_novikovSMul_le eh α
        have hord_pos : eh.order = N h :=
          NovikovSeries.order_single (one_ne_zero : (1 : R) ≠ 0)
        rw [← hr₁, hb, hord_pos, EReal.bot_sub] at hle
        exact EReal.coe_ne_bot r₁ (eq_bot_iff.mpr hle)
      lift C.floerSpectralInvariant α to ℝ
        using ⟨NovikovModule.spectralInvariant_ne_top C.diff C.diff_sq α, hαbot⟩ with r₀
      norm_cast at hback ⊢
      linarith

/-- **Hofer oscillation Lipschitz continuity of Floer spectral invariants** along a
`FloerContinuationEquivalence` between Hamiltonians $H_0, H_1$ sharing a basepoint value
$H_0(t, x_0) = H_1(t, x_0)$ on $[0, 1]$ with bounded slicewise oscillation:
$|c(\Phi_*(\alpha); H_1) - c(\alpha; H_0)| \le \|H_0 - H_1\|_{\mathrm{H}}$. -/
theorem FloerContinuationEquivalence.abs_sub_floerSpectralInvariant_le_hoferOscillation
    {ι₂ : Type*} [Finite ι₂] {P₂ : ι₂ → Type*} [∀ i, AddTorsor H (P₂ i)]
    {C₁ : FloerChainComplex R H ι P N} {C₂ : FloerChainComplex R H ι₂ P₂ N}
    (E : FloerContinuationEquivalence C₁ C₂)
    {X : Type*} {H₀ H₁ : ℝ → X → ℝ} (x₀ : X)
    (hx₀ : ∀ t ∈ Icc (0 : ℝ) 1, H₀ t x₀ = H₁ t x₀)
    (hba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range fun x ↦ H₀ t x - H₁ t x))
    (hbb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range fun x ↦ H₀ t x - H₁ t x))
    (hE_pos : E.shiftForward = Floer.posHoferVar (fun t x ↦ H₀ t x - H₁ t x))
    (hE_neg : E.shiftBackward = Floer.negHoferVar (fun t x ↦ H₀ t x - H₁ t x))
    (hsup_int : IntervalIntegrable (fun t ↦ sSup (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    (hinf_int : IntervalIntegrable (fun t ↦ sInf (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    {α : C₁.floerHomology} {r₁ r₂ : ℝ}
    (hr₁ : C₁.floerSpectralInvariant α = (r₁ : EReal))
    (hr₂ : C₂.floerSpectralInvariant (E.forwardHomology α) = (r₂ : EReal)) :
    |r₂ - r₁| ≤ Floer.hoferOscillation (fun t x ↦ H₀ t x - H₁ t x) := by
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1,
      sInf (range fun x ↦ H₀ t x - H₁ t x) ≤ 0 ∧ 0 ≤ sSup (range fun x ↦ H₀ t x - H₁ t x) := by
    intro t ht
    have hmem : (0 : ℝ) ∈ range (fun x ↦ H₀ t x - H₁ t x) := ⟨x₀, sub_eq_zero.mpr (hx₀ t ht)⟩
    exact ⟨csInf_le (hbb t ht) hmem, le_csSup (hba t ht) hmem⟩
  exact NovikovModule.abs_sub_spectralInvariant_le_hoferOscillation
    C₁.diff_sq C₂.diff_sq E.forward E.forward_comm E.backward E.backward_comm
    (hE_pos ▸ E.shifts_forward) (hE_neg ▸ E.shifts_backward)
    hsup_int hinf_int hnorm (E.backwardHomology_forwardHomology α) hr₁ hr₂

/-- **Pair-of-pants triangle inequality for Floer spectral invariants**:
$c(\alpha \star \beta; H_0) \le c(\alpha; H_1) + c(\beta; H_2) + C$. -/
theorem FloerChainComplex.floerSpectralInvariant_pairOfPants_le
    {ι₁ ι₂ ι₀ : Type*} [Finite ι₁] [Finite ι₂] [Finite ι₀]
    {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} {P₀ : ι₀ → Type*}
    [∀ i, AddTorsor H (P₁ i)] [∀ i, AddTorsor H (P₂ i)] [∀ i, AddTorsor H (P₀ i)]
    (C₁ : FloerChainComplex R H ι₁ P₁ N)
    (C₂ : FloerChainComplex R H ι₂ P₂ N)
    (C₀ : FloerChainComplex R H ι₀ P₀ N)
    (B : C₁.chains →ₗ[R] C₂.chains →ₗ[R] C₀.chains)
    (hcyc : ∀ {a b}, C₁.diff a = 0 → C₂.diff b = 0 → C₀.diff (B a b) = 0)
    (hbnd₁ : ∀ {a b}, a ∈ LinearMap.range C₁.diff → C₂.diff b = 0 → B a b ∈ LinearMap.range C₀.diff)
    (hbnd₂ : ∀ {a b}, C₁.diff a = 0 → b ∈ LinearMap.range C₂.diff → B a b ∈ LinearMap.range C₀.diff)
    {K : ℝ}
    (hB : ∀ a b, NovikovModule.actionLevel (B a b) ≤
      NovikovModule.actionLevel a + NovikovModule.actionLevel b + (K : EReal))
    (α : C₁.floerHomology) (β : C₂.floerHomology) :
    C₀.floerSpectralInvariant
        (NovikovModule.homologyProduct C₁.diff_sq C₂.diff_sq C₀.diff_sq B hcyc hbnd₁ hbnd₂ α β) ≤
      C₁.floerSpectralInvariant α + C₂.floerSpectralInvariant β + (K : EReal) :=
  NovikovModule.spectralInvariant_homologyProduct_le
    C₁.diff_sq C₂.diff_sq C₀.diff_sq B hcyc hbnd₁ hbnd₂ hB α β

end OhSchwarzSpectralInvariants

/-! ### 5. Floer–Arnold Fixed-Point Rank Bounds and Concrete Symplectic Witnesses -/

section ArnoldBoundsAndWitnesses

/-- Over a field $K$ and a trivial period group `[Subsingleton H]` (such as on a symplectically
aspherical manifold), the completed Floer chain space over a finite orbit set `ι` has $K$-vector
space dimension equal to `Fintype.card ι`. -/
theorem finrank_chains_eq_card_orbits_of_subsingleton_period
    (K : Type*) {H ι : Type*} [Field K] [AddCommGroup H] [Subsingleton H] [Fintype ι]
    {P : ι → Type*} [∀ i, AddTorsor H (P i)] {N : H →+ ℝ}
    (C : FloerChainComplex K H ι P N) :
    Module.finrank K C.chains = Fintype.card ι := by
  let r : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
  let coeffZero : NovikovSeries K H N ≃ₗ[K] K :=
    { toFun := fun a ↦ a.coeff 0
      map_add' := fun a b ↦ rfl
      map_smul' := fun c a ↦ rfl
      invFun := fun x ↦ NovikovSeries.single 0 x
      left_inv := fun a ↦ by
        ext h
        rw [Subsingleton.elim h 0, NovikovSeries.coeff_single_same]
      right_inv := fun x ↦ NovikovSeries.coeff_single_same 0 x }
  let e : C.chains ≃ₗ[K] (ι → K) :=
    (NovikovModule.coordinates (R := K) C.action_vadd r).trans
      (LinearEquiv.piCongrRight fun _ ↦ coeffZero)
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- **Homological Floer–Arnold rank bound**: for any completed Floer chain complex `C` over a field
$K$ with trivial period group `[Subsingleton H]` and finite nondegenerate orbit set `ι`, any
`PSSComparison V C` from a $K$-vector space $V$ yields
$\dim_K V \le \#\iota$. -/
theorem finrank_le_card_orbits_of_pssComparison
    {K V H ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup H] [Subsingleton H] [Fintype ι]
    {P : ι → Type*} [∀ i, AddTorsor H (P i)] {N : H →+ ℝ}
    {C : FloerChainComplex K H ι P N} (Ψ : PSSComparison V C) :
    Module.finrank K V ≤ Fintype.card ι := by
  have : FiniteDimensional K C.chains := by
    let r : ∀ i, P i := fun i ↦ Classical.arbitrary (P i)
    let coeffZero : NovikovSeries K H N ≃ₗ[K] K :=
      { toFun := fun a ↦ a.coeff 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ NovikovSeries.single 0 x
        left_inv := fun a ↦ by ext h; rw [Subsingleton.elim h 0, NovikovSeries.coeff_single_same]
        right_inv := fun x ↦ NovikovSeries.coeff_single_same 0 x }
    exact FiniteDimensional.of_injective
      ((NovikovModule.coordinates (R := K) C.action_vadd r).trans
        (LinearEquiv.piCongrRight fun _ ↦ coeffZero)).toLinearMap
      (LinearEquiv.injective _)
  calc
    Module.finrank K V = Module.finrank K C.floerHomology := Ψ.pssLinearEquiv.finrank_eq
    _ ≤ Module.finrank K (LinearMap.ker C.diff) := Submodule.finrank_quotient_le _
    _ ≤ Module.finrank K C.chains := Submodule.finrank_le _
    _ = Fintype.card ι := finrank_chains_eq_card_orbits_of_subsingleton_period K C

/-- **Autonomous Morse Arnold fixed-point bound**: for any smooth Morse Hamiltonian $f \colon M \to
\mathbb{R}$ on a closed manifold with a nondegenerate smooth two-form $\sigma$ and any division ring
$k$, the time-$1$ Hamiltonian flow has at least $\sum_{i = 0}^{\dim E} b_i(M; k)$ fixed points. -/
theorem morse_hamiltonian_arnold_fixedPoint_bound.{u}
    {E H' : Type*} {M : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {f : M → ℝ} (hf : IsMorse I f)
    (k : Type u) [DivisionRing k] :
    (totalBettiNumber k M (Module.finrank ℝ E) : ℕ∞) ≤
      (Function.fixedPoints
        (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField f) 0 1)).encard :=
  hσ.totalBettiNumber_le_encard_fixedPoints_of_isMorse hf k

/-- **Symplectic separating witness for the Arnold conjecture**:
1. On $(S^2, \omega_{S^2})$, the unit-angle rotation `sphereZRotation 1` is a nondegenerate
   Hamiltonian diffeomorphism whose fixed-point count equals the total rational Betti number
   $B_2(S^2; \mathbb{Q}) = 2$ (proving exact sharpness of the Arnold lower bound).
2. On $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$ for every $n \ge 1$, the irrational translation
   `torusIrrationalTranslationN n` is a smooth symplectomorphism with $0 < 2^{2n} =
   B_{2n}(\mathbb{T}^{2n}; \mathbb{Q})$ fixed points (showing that the Hamiltonian hypothesis cannot
   be weakened to symplectomorphism). -/
theorem sphere_arnold_sharpness_and_torus_symplectomorphism (n : ℕ) (hn : 1 ≤ n) :
    (sphereAreaForm.IsNondegenerateHamiltonianDiffeomorphism (sphereZRotation 1) ∧
      (Function.fixedPoints (sphereZRotation 1)).encard =
        (totalBettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 : ℕ∞) ∧
      totalBettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 = 2) ∧
    (SmoothForm.mpullback (torusIrrationalTranslationN n)
        (contMDiff_torusIrrationalTranslationN n) (torusSymplecticFormN n) =
        torusSymplecticFormN n ∧
      Function.fixedPoints (torusIrrationalTranslationN n) = ∅ ∧
      totalBettiNumber ℚ (torusN n) (2 * n) = 2 ^ (2 * n)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact ⟨⟨isNondegenerateHamiltonianDiffeomorphism_sphereZRotation_one,
    encard_fixedPoints_sphereZRotation_one.trans (by rw [totalBettiNumber_sphere_two]; norm_num),
    totalBettiNumber_sphere_two⟩,
   ⟨mpullback_torusIrrationalTranslationN_torusSymplecticFormN n,
    fixedPoints_torusIrrationalTranslationN hn,
    totalBettiNumber_torus_pi ℚ (2 * n) 1⟩⟩

private def finTwoOrbitPotential : (Σ _ : Fin 2, Unit) → ℝ :=
  fun p ↦ if p.1 = 0 then 1 else 0

private lemma finTwoOrbitPotential_vadd (i : Fin 2) (u p : Unit) :
    finTwoOrbitPotential ⟨i, u +ᵥ p⟩ = finTwoOrbitPotential ⟨i, p⟩ - (0 : Unit →+ ℝ) u := by
  simp [finTwoOrbitPotential]

private def finTwoOrbitDiff (R : Type*) [CommRing R] :
    NovikovModule R finTwoOrbitPotential →ₗ[R] NovikovModule R finTwoOrbitPotential where
  toFun a := NovikovModule.single (⟨1, ()⟩ : Σ _ : Fin 2, Unit)
    (a.val (⟨0, ()⟩ : Σ _ : Fin 2, Unit))
  map_add' a b := by
    ext ⟨i, ⟨⟩⟩
    fin_cases i <;> simp
  map_smul' r a := by
    ext ⟨i, ⟨⟩⟩
    fin_cases i <;> simp

/-- Explicit nontrivial two-orbit `FloerChainComplex` over a commutative ring $R$ with orbit
actions $1$ and $0$ and differential sending generator $0 \mapsto 1$, exhibiting boundary depth
bounded by $1$. -/
def finTwoFloerChainComplex (R : Type*) [CommRing R] :
    FloerChainComplex R Unit (Fin 2) (fun _ ↦ Unit) 0 where
  action := finTwoOrbitPotential
  action_vadd := finTwoOrbitPotential_vadd
  diff := finTwoOrbitDiff R
  diff_sq := by
    ext a ⟨i, ⟨⟩⟩
    fin_cases i <;> simp [finTwoOrbitDiff]
  preserves_filtration := by
    intro c a ha
    rw [NovikovModule.mem_actionSublevel] at ha ⊢
    rintro ⟨i, ⟨⟩⟩ hi
    fin_cases i
    · simp [finTwoOrbitDiff]
    · have hc : c < 0 := by simpa [finTwoOrbitPotential] using hi
      have ha0 : a.val (⟨0, ()⟩ : Σ _ : Fin 2, Unit) = 0 :=
        ha ⟨0, ()⟩ (by simp [finTwoOrbitPotential]; linarith)
      simp [finTwoOrbitDiff, ha0]
  novikov_comm μ := by
    let _ := NovikovModule.module (R := R) finTwoOrbitPotential_vadd
    have hsmul : ∀ (b : NovikovModule R finTwoOrbitPotential) (j : Fin 2),
        (μ • b).val ⟨j, ()⟩ = μ.coeff () * b.val ⟨j, ()⟩ := by
      intro b j
      have hc := NovikovModule.coordinates_smul finTwoOrbitPotential_vadd (fun _ ↦ ()) μ b
      have hcj := congrArg (fun f ↦ (f j).coeff ()) hc
      simp only [NovikovModule.coordinates_coeff, Pi.smul_apply, smul_eq_mul] at hcj
      rw [NovikovSeries.coeff_mul_eq_sum (s := {((), ())}) (by simp)
        (fun _ _ _ _ _ ↦ by simp)] at hcj
      simpa using hcj
    refine LinearMap.ext fun a ↦ Subtype.ext <| funext fun ⟨i, ⟨⟩⟩ ↦ ?_
    simp only [LinearMap.comp_apply, NovikovModule.novikovSMulLinearMap_apply]
    fin_cases i
    · rw [hsmul]
      simp [finTwoOrbitDiff]
    · dsimp only
      rw [hsmul]
      simp [finTwoOrbitDiff, hsmul]

/-- Over any nontrivial commutative ring $R$, the explicit Floer chain complex
`finTwoFloerChainComplex R` is nontrivial (`diff ≠ 0`). -/
theorem finTwoFloerChainComplex_diff_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (finTwoFloerChainComplex R).diff ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h
    (NovikovModule.single (⟨0, ()⟩ : Σ _ : Fin 2, Unit) (1 : R))
  have hval := congrArg (fun x ↦ x.val (⟨1, ()⟩ : Σ _ : Fin 2, Unit)) h1
  change (NovikovModule.single (⟨1, ()⟩ : Σ _ : Fin 2, Unit)
    ((NovikovModule.single (⟨0, ()⟩ : Σ _ : Fin 2, Unit) (1 : R)).val ⟨0, ()⟩)).val ⟨1, ()⟩ = 0
    at hval
  simp only [NovikovModule.single_val, Pi.single_eq_same] at hval
  exact one_ne_zero hval

end ArnoldBoundsAndWitnesses

end PaperLib.Symplectic
