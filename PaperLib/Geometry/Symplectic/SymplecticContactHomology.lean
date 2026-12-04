module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Geometry.Symplectic.LagrangianFloerFukaya
public import PaperLib.Geometry.SymplecticContact.ContactReebLegendrian
public import PaperLib.Geometry.SymplecticContact.LiouvilleWeinstein
public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction
public import PaperLib.Geometry.SymplecticFloer.SymplecticCapacity
public import PaperLib.Geometry.SymplecticFloer.WeinsteinConjecture.Basic

import PaperLib.Geometry.Symplectic.ConvexCapacity

/-!
# Symplectic Cohomology, Contact Homology DGAs, ECH Capacities, and Symplectic Capacity Hierarchy

This module develops Viterbo symplectic cohomology and Ritter's unital vanishing theorem,
Chekanov–Eliashberg Legendrian contact homology differential graded algebras with augmentations and
linearized contact cohomology, Hutchings's embedded contact homology (ECH) index, $U$-map
capacities, and symplectic field theory (SFT) Koszul-commutative DG algebras, together with the
Euclidean symplectic capacity sandwich and convex/non-convex separation theorems:

1. **Liouville cobordisms, Viterbo symplectic cohomology, and Ritter's vanishing theorem**:
   bridges empty-input Liouville cobordisms to `TauCeti.IsLiouvilleDomain`, constructs symplectic
   cohomology `PaperLib.Symplectic.SlopeContinuationTower.symplecticCohomology` as the directed
   colimit $\varinjlim_{w} HF^*(W, H_w; R)$ over radial slopes, proves the exact two-way
   finite-slope Ritter vanishing equivalence ($\mathrm{SH}^*(W) = 0 \iff \exists w \ge w_0,\;
   \kappa_{w_0, w}(1) = 0$), deduces simultaneous vanishing of every unital
   $\mathrm{SH}^*(W)$-module (such as wrapped Floer cohomology), and proves Viterbo transfer
   nonvanishing obstructions along unital ring maps.
2. **Strict-contactomorphism Reeb invariance, Chekanov–Eliashberg DGA, and augmentations**:
   proves strict-contactomorphism invariance of `HasClosedReebOrbit` and Reeb period integrals,
   defines `PaperLib.Symplectic.ChekanovEliashbergDGA` (packaging `TauCeti.IsDGAlgebra` with an
   action-decreasing Reeb-chord filtration) and `PaperLib.Symplectic.LegendrianAugmentation`, proves
   DGA equivalence invariance of augmentability, proves that $\partial_{\mathrm{CE}}$ preserves
   $(\ker \varepsilon)^2$ and descends to a square-zero Chekanov linearized differential on
   $(\ker \varepsilon) / (\ker \varepsilon)^2$, and proves the unit-boundary non-augmentability
   obstruction ($\exists a,\; \partial_{\mathrm{CE}} a = 1 \implies$ no augmentation exists and
   contact cohomology vanishes).
3. **Embedded contact homology (ECH) orbit sets, Hutchings index, $U$-map capacities, and SFT**:
   defines `PaperLib.Symplectic.ReebOrbitParity`, `PaperLib.Symplectic.ECHOrbitSet` with the
   hyperbolic multiplicity bound $m(\gamma) \le 1$, Reeb action positivity, Hutchings's ECH index
   `PaperLib.Symplectic.echIndex` with cobordism stacking additivity, monotone ECH capacity spectra
   `PaperLib.Symplectic.ECHCapacitySpectrum` obeying exact Liouville cobordism monotonicity, and SFT
   graded-commutative DG algebras `PaperLib.Symplectic.SFTCommDGAlgebra` with odd-generator
   nilpotence and non-commutative matrix separation.
4. **Symplectic capacity sandwich and convex versus non-convex capacity comparison**:
   assembles the normalized capacity sandwich $c_G(U) \le c(U) \le c_Z(U)$ on open subsets of
   $\mathbb{R}^n \times \mathbb{R}^n$, the convex coincidence sandwich
   $c_G(U) \le c_{\mathrm{HZ}}(U) = c_{\mathrm{EHZ}}(U) \le c_Z(U)$ proved under standard Lean
   axioms from `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_eq_ehzCapacity_of_convex`, and
   the standard Lean axioms ball coincidence and disconnected non-convex strict inequality
   $c_{\mathrm{HZ}} < c_{\mathrm{EHZ}}$ on `TauCeti.twoDisjointBallsOne`.
-/

public section

noncomputable section

open Function Set Symplectic TauCeti Topology
open scoped ContDiff DirectSum ENNReal Manifold

namespace PaperLib.Symplectic

/-! ### 1. Viterbo Symplectic Cohomology and Ritter's Unital Vanishing Dichotomy -/

section ViterboSymplecticCohomology

/-- Every exact Liouville cobordism $(W, \sigma, \alpha)$ with empty incoming boundary
($\partial_- W = \emptyset$) on a finite-dimensional Hausdorff smooth manifold defines a
`TauCeti.IsLiouvilleDomain` whose ambient two-form $\sigma$ is symplectic. -/
theorem isLiouvilleDomain_and_isSymplectic_of_empty_cobordism
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W bdryPlus : Set M}
    (hW : IsLiouvilleCobordism σ α W ∅ bdryPlus) :
    IsLiouvilleDomain σ α W ∧ σ.IsSymplectic :=
  ⟨hW.isLiouvilleDomain, hW.isSymplectic⟩

/-- Directed slope system of fixed-slope Hamiltonian Floer cohomology groups $HF^*(W, H_w; R)$ over
a preordered set of radial slopes `ι`, connected by monotone continuation maps for $w_1 \le w_2$. -/
structure SlopeContinuationTower (R ι : Type*) [CommRing R] [Preorder ι] where
  /-- Fixed-slope Hamiltonian Floer cohomology module $HF^*(W, H_w; R)$ at slope $w \in \iota$. -/
  floerAtSlope : ι → Type*
  /-- Additive group instance on each fixed-slope Floer cohomology module. -/
  instAddGroup : ∀ w, AddCommGroup (floerAtSlope w)
  /-- $R$-module instance on each fixed-slope Floer cohomology module. -/
  instModule : ∀ w, Module R (floerAtSlope w)
  /-- Monotone slope continuation homomorphism $HF^*(H_{w_1}) \to HF^*(H_{w_2})$ for $w_1 \le w_2$.
  -/
  continuation : ∀ (w₁ w₂ : ι), w₁ ≤ w₂ → floerAtSlope w₁ →ₗ[R] floerAtSlope w₂
  /-- Identity continuation at equal slopes. -/
  continuation_id : ∀ (w : ι) (x : floerAtSlope w), continuation w w le_rfl x = x
  /-- Functoriality of monotone continuation homomorphisms across $w_1 \le w_2 \le w_3$. -/
  continuation_comp : ∀ {w₁ w₂ w₃ : ι} (h₁₂ : w₁ ≤ w₂) (h₂₃ : w₂ ≤ w₃)
    (x : floerAtSlope w₁),
    continuation w₂ w₃ h₂₃ (continuation w₁ w₂ h₁₂ x) =
      continuation w₁ w₃ (h₁₂.trans h₂₃) x

attribute [instance] SlopeContinuationTower.instAddGroup SlopeContinuationTower.instModule

namespace SlopeContinuationTower

variable {R ι : Type*} [CommRing R] [Preorder ι] (T : SlopeContinuationTower R ι)

instance instDirectedSystem :
    DirectedSystem T.floerAtSlope (fun i j h ↦ T.continuation i j h) where
  map_self i x := T.continuation_id i x
  map_map {_ _ _} hij hjk x := T.continuation_comp hij hjk x

/-- **Viterbo symplectic cohomology** $\mathrm{SH}^*(W; R) = \varinjlim_{w \in \iota} HF^*(H_w; R)$
constructed as the $R$-module direct limit of fixed-slope Floer cohomology along monotone
continuation maps. -/
abbrev symplecticCohomology [DecidableEq ι] : Type _ :=
  Module.DirectLimit T.floerAtSlope (fun i j h ↦ T.continuation i j h)

/-- Canonical Viterbo slope-comparison map $c_w^* \colon HF^*(H_w; R) \to \mathrm{SH}^*(W; R)$. -/
abbrev ofSlope [DecidableEq ι] (w : ι) :
    T.floerAtSlope w →ₗ[R] T.symplecticCohomology :=
  Module.DirectLimit.of R ι T.floerAtSlope (fun i j h ↦ T.continuation i j h) w

/-- Compatibility of `ofSlope` with monotone slope continuation maps. -/
theorem ofSlope_continuation [DecidableEq ι]
    {w₁ w₂ : ι} (h : w₁ ≤ w₂) (x : T.floerAtSlope w₁) :
    T.ofSlope w₂ (T.continuation w₁ w₂ h x) = T.ofSlope w₁ x :=
  Module.DirectLimit.of_f (f := fun i j hij ↦ T.continuation i j hij) (hij := h)

/-- Universal colimit property of `symplecticCohomology` out of compatible linear maps on each
slope. -/
abbrev liftSymplecticCohomology [DecidableEq ι]
    {N : Type*} [AddCommGroup N] [Module R N]
    (g : ∀ w, T.floerAtSlope w →ₗ[R] N)
    (hg : ∀ {w₁ w₂ : ι} (h : w₁ ≤ w₂) (x : T.floerAtSlope w₁),
      g w₂ (T.continuation w₁ w₂ h x) = g w₁ x) :
    T.symplecticCohomology →ₗ[R] N :=
  Module.DirectLimit.lift R ι T.floerAtSlope (fun i j h ↦ T.continuation i j h) g
    fun _ _ h x ↦ hg h x

/-- A fixed-slope Floer class vanishes in `T.symplecticCohomology` if and only if it is killed by
continuation to some finite higher slope $w' \ge w$. -/
theorem ofSlope_eq_zero_iff [IsDirectedOrder ι] [DecidableEq ι]
    {w : ι} {x : T.floerAtSlope w} :
    T.ofSlope w x = 0 ↔ ∃ w' : ι, ∃ hww' : w ≤ w', T.continuation w w' hww' x = 0 := by
  have : Nonempty ι := ⟨w⟩
  refine ⟨fun h0 ↦ Module.DirectLimit.of.zero_exact h0, ?_⟩
  rintro ⟨w', hww', hx0⟩
  rw [← T.ofSlope_continuation hww' x, hx0, map_zero]

/-- **Ritter's finite-slope unital vanishing theorem**: when `T.symplecticCohomology` carries a
bilinear pair-of-pants product `pantsMul` for which `T.ofSlope w₀ unitClass` is a left identity,
symplectic cohomology vanishes (`Subsingleton T.symplecticCohomology`) if and only if `unitClass`
is killed by monotone continuation at some finite slope $w \ge w_0$. -/
theorem subsingleton_symplecticCohomology_iff_exists_continuation_unit_zero
    [IsDirectedOrder ι] [DecidableEq ι]
    (pantsMul : T.symplecticCohomology →ₗ[R] T.symplecticCohomology →ₗ[R] T.symplecticCohomology)
    {w₀ : ι} {unitClass : T.floerAtSlope w₀}
    (hone : ∀ y : T.symplecticCohomology, pantsMul (T.ofSlope w₀ unitClass) y = y) :
    Subsingleton T.symplecticCohomology ↔
      ∃ w : ι, ∃ hw : w₀ ≤ w, T.continuation w₀ w hw unitClass = 0 := by
  rw [← T.ofSlope_eq_zero_iff]
  refine ⟨fun _ ↦ Subsingleton.elim _ 0, fun h0 ↦ ⟨fun x y ↦ ?_⟩⟩
  rw [← hone x, ← hone y, h0]
  simp

/-- **Ritter module-vanishing corollary**: if the small-slope unit `unitClass` is killed by
continuation at some slope $w \ge w_0$, then every unital module $M$ over a ring $S$ receiving
`T.symplecticCohomology` unital-additively (such as wrapped Floer cohomology $\mathrm{HW}^*(L)$) is
`Subsingleton`. -/
theorem subsingleton_module_of_continuation_unit_zero
    [DecidableEq ι]
    {S : Type*} [Ring S] (e : T.symplecticCohomology →+ S)
    {w₀ : ι} {unitClass : T.floerAtSlope w₀}
    (hone : e (T.ofSlope w₀ unitClass) = 1)
    {w : ι} (hw : w₀ ≤ w) (hkill : T.continuation w₀ w hw unitClass = 0)
    (M : Type*) [AddCommMonoid M] [Module S M] :
    Subsingleton M := by
  have h10 : (1 : S) = 0 := by
    rw [← hone, ← T.ofSlope_continuation hw unitClass, hkill, map_zero, map_zero]
  refine ⟨fun x y ↦ ?_⟩
  rw [← one_smul S x, ← one_smul S y, h10, zero_smul, zero_smul]

end SlopeContinuationTower

/-- **Viterbo transfer nonvanishing obstruction**: along any unital ring homomorphism
$\Phi \colon \mathrm{SH}^*(W) \to \mathrm{SH}^*(V)$ induced by an exact Liouville subdomain
embedding $V \hookrightarrow W$, nontriviality of $\mathrm{SH}^*(V)$ forces nontriviality of
$\mathrm{SH}^*(W)$ (equivalently, vanishing of $\mathrm{SH}^*(W)$ forces vanishing of
$\mathrm{SH}^*(V)$). -/
theorem viterboTransfer_nontrivial_and_subsingleton
    {SH_W SH_V : Type*} [Ring SH_W] [Ring SH_V] (Φ : SH_W →+* SH_V) :
    (Nontrivial SH_V → Nontrivial SH_W) ∧ (Subsingleton SH_W → Subsingleton SH_V) :=
  ⟨fun hV ↦ by let _ := hV; exact Φ.domain_nontrivial, fun _ ↦
    subsingleton_of_zero_eq_one (by rw [← map_zero Φ, ← map_one Φ, Subsingleton.elim 0 1])⟩

end ViterboSymplecticCohomology

/-! ### 2. Strict Contactomorphism Reeb Invariance and Chekanov–Eliashberg Legendrian DGA -/

section ChekanovEliashbergDGA

/-- Strict contactomorphisms preserve and reflect `TauCeti.SmoothForm.HasClosedReebOrbit` and map
every $T$-periodic Reeb integral curve to a $T$-periodic Reeb integral curve of contact action
$\int_0^T (e \circ \gamma)^*\beta = T$. -/
theorem hasClosedReebOrbit_iff_and_action_of_isStrictContactomorphism
    {E H M F H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {e : M ≃ₘ⟮I, J⟯ N} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (he : e.IsStrictContactomorphism α β) (hβ : β.IsContactForm) :
    (β.HasClosedReebOrbit ↔ α.HasClosedReebOrbit) ∧
      ∀ {γ : ℝ → M}, IsMIntegralCurve γ α.reebVectorField → ∀ T : ℝ,
        pathIntegral β.1 (e ∘ γ) 0 T = T := by
  refine ⟨?_, fun hγ T ↦ ?_⟩
  · simp only [SmoothForm.hasClosedReebOrbit_iff]
    exact exists_congr fun T ↦ ⟨fun ⟨γ, hT, hγ, hper⟩ ↦
        let ⟨γ', hγ', hper'⟩ := (he.exists_periodic_reebIntegralCurve_iff hβ T).mp ⟨γ, hγ, hper⟩
        ⟨γ', hT, hγ', hper'⟩,
      fun ⟨γ', hT, hγ', hper'⟩ ↦
        let ⟨γ, hγ, hper⟩ := (he.exists_periodic_reebIntegralCurve_iff hβ T).mpr ⟨γ', hγ', hper'⟩
        ⟨γ, hT, hγ, hper⟩⟩
  · rw [hβ.pathIntegral_of_isMIntegralCurve_reebVectorField
      (he.isMIntegralCurve_reebVectorField_comp hβ hγ) 0 T, sub_zero]

/-- **Chekanov–Eliashberg Legendrian contact homology DGA**: an internally $\mathbb{Z}$-graded
differential graded $R$-algebra $(A, \mathcal{A}_\bullet, \partial_{\mathrm{CE}})$ equipped with a
monotone Reeb-chord action filtration $\mathcal{F}_{\le L} A$ preserved by $\partial_{\mathrm{CE}}$
(by positivity of $d\alpha$-energy on rigid holomorphic disks) and subadditive under products. -/
structure ChekanovEliashbergDGA (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- Maslov $\mathbb{Z}$-grading submodules $\mathcal{A}_p \subseteq A$. -/
  grading : ℤ → Submodule R A
  /-- Internal graded $R$-algebra decomposition on `grading`. -/
  instGraded : GradedAlgebra grading
  /-- Chekanov–Eliashberg differential $\partial_{\mathrm{CE}} \colon A \to A$. -/
  diff : A →ₗ[R] A
  /-- Unital differential graded $R$-algebra structure ($\partial_{\mathrm{CE}}^2 = 0$, degree $+1$,
  graded Leibniz rule). -/
  isDG : IsDGAlgebra grading diff
  /-- Increasing Reeb-chord action filtration $\mathcal{F}_{\le L} A$ ($L \in \mathbb{R}$). -/
  actionSubmodule : ℝ → Submodule R A
  /-- Monotonicity of `actionSubmodule` with respect to action cutoff $L$. -/
  action_mono : Monotone actionSubmodule
  /-- Stokes $d\alpha$-energy nonnegativity:
  $\partial_{\mathrm{CE}}(\mathcal{F}_{\le L} A) \subseteq \mathcal{F}_{\le L} A$. -/
  diff_mapsTo_action : ∀ (L : ℝ) {x : A}, x ∈ actionSubmodule L → diff x ∈ actionSubmodule L
  /-- Additivity of Reeb-chord action filtration across word multiplication. -/
  mul_mem_action_add : ∀ {L₁ L₂ : ℝ} {x y : A},
    x ∈ actionSubmodule L₁ → y ∈ actionSubmodule L₂ → x * y ∈ actionSubmodule (L₁ + L₂)

attribute [instance] ChekanovEliashbergDGA.instGraded

namespace ChekanovEliashbergDGA

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (CE : ChekanovEliashbergDGA R A)

/-- **Legendrian contact cohomology algebra** $H^*(A, \partial_{\mathrm{CE}}) = \ker
\partial_{\mathrm{CE}} / \mathrm{im}\,\partial_{\mathrm{CE}}$. -/
abbrev contactCohomologyAlgebra : Type _ := CE.isDG.Cohomology

/-- Iterated products of elements in action filtrations $L_1, L_2, L_3$ lie in
$\mathcal{F}_{\le L_1 + L_2 + L_3} A$, and $\partial_{\mathrm{CE}}$ preserves that sublevel. -/
theorem diff_triple_mul_mem_action {L₁ L₂ L₃ : ℝ} {x y z : A}
    (hx : x ∈ CE.actionSubmodule L₁) (hy : y ∈ CE.actionSubmodule L₂)
    (hz : z ∈ CE.actionSubmodule L₃) :
    CE.diff (x * y * z) ∈ CE.actionSubmodule (L₁ + L₂ + L₃) :=
  CE.diff_mapsTo_action _ (CE.mul_mem_action_add (CE.mul_mem_action_add hx hy) hz)

end ChekanovEliashbergDGA

/-- A **graded augmentation** $\varepsilon \colon (A, \partial_{\mathrm{CE}}) \to (R, 0)$ of a
`ChekanovEliashbergDGA`: a unital $R$-algebra homomorphism annihilating $\mathrm{im}\,
\partial_{\mathrm{CE}}$ and supported in degree $0$. -/
structure LegendrianAugmentation {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (CE : ChekanovEliashbergDGA R A) where
  /-- Underlying unital $R$-algebra homomorphism $\varepsilon \colon A \to R$. -/
  augHom : A →ₐ[R] R
  /-- Chain-map vanishing $\varepsilon(\partial_{\mathrm{CE}} a) = 0$. -/
  comp_diff_eq_zero : ∀ a : A, augHom (CE.diff a) = 0
  /-- Degree-$0$ concentration: $\varepsilon$ vanishes on $\mathcal{A}_p$ for every $p \neq 0$. -/
  eq_zero_of_mem_ne_zero : ∀ {p : ℤ} {a : A}, p ≠ 0 → a ∈ CE.grading p → augHom a = 0

namespace LegendrianAugmentation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {CE : ChekanovEliashbergDGA R A} (ε : LegendrianAugmentation CE)

/-- Pullback of a `LegendrianAugmentation` along a degree-preserving DGA algebra morphism
$F \colon (A_1, \partial_1) \to (A_2, \partial_2)$. -/
def pullback {A₁ : Type*} [Ring A₁] [Algebra R A₁] {CE₁ : ChekanovEliashbergDGA R A₁}
    (F : A₁ →ₐ[R] A) (hdiff : ∀ a, F (CE₁.diff a) = CE.diff (F a))
    (hdeg : ∀ {p : ℤ} {a : A₁}, a ∈ CE₁.grading p → F a ∈ CE.grading p) :
    LegendrianAugmentation CE₁ where
  augHom := ε.augHom.comp F
  comp_diff_eq_zero a := by simp [AlgHom.comp_apply, hdiff a, ε.comp_diff_eq_zero]
  eq_zero_of_mem_ne_zero hp ha := ε.eq_zero_of_mem_ne_zero hp (hdeg ha)

/-- **Tame DGA equivalence invariance of augmentability**: mutually inverse (or two-way chain)
degree-preserving DGA morphisms between `CE₁` and `CE₂` preserve and reflect the existence of a
`LegendrianAugmentation`. -/
theorem nonempty_iff_of_dgaChainPair
    {A₁ A₂ : Type*} [Ring A₁] [Algebra R A₁] [Ring A₂] [Algebra R A₂]
    {CE₁ : ChekanovEliashbergDGA R A₁} {CE₂ : ChekanovEliashbergDGA R A₂}
    (F : A₁ →ₐ[R] A₂) (G : A₂ →ₐ[R] A₁)
    (hFdiff : ∀ a, F (CE₁.diff a) = CE₂.diff (F a))
    (hFdeg : ∀ {p : ℤ} {a : A₁}, a ∈ CE₁.grading p → F a ∈ CE₂.grading p)
    (hGdiff : ∀ b, G (CE₂.diff b) = CE₁.diff (G b))
    (hGdeg : ∀ {p : ℤ} {b : A₂}, b ∈ CE₂.grading p → G b ∈ CE₁.grading p) :
    Nonempty (LegendrianAugmentation CE₁) ↔ Nonempty (LegendrianAugmentation CE₂) :=
  ⟨fun ⟨ε₁⟩ ↦ ⟨ε₁.pullback G hGdiff hGdeg⟩, fun ⟨ε₂⟩ ↦ ⟨ε₂.pullback F hFdiff hFdeg⟩⟩

/-- Augmentation kernel submodule $\ker \varepsilon \subseteq A$. -/
def augKer : Submodule R A :=
  LinearMap.ker ε.augHom.toLinearMap

/-- Squared augmentation-kernel submodule $(\ker \varepsilon)^2 = \mathrm{span}_R \{x y \mid x, y
\in \ker \varepsilon\} \subseteq A$. -/
def augKerSq : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ ε.augKer, ∃ y ∈ ε.augKer, x * y = z}

/-- Every element in $\mathrm{im}\,\partial_{\mathrm{CE}}$ lies in `ε.augKer`. -/
theorem diff_mem_augKer (a : A) : CE.diff a ∈ ε.augKer :=
  ε.comp_diff_eq_zero a

/-- An augmentation evaluates every element $w \in A$ solely on its degree-$0$ homogeneous
component. -/
theorem augHom_eq_decompose_zero (w : A) :
    ε.augHom w = ε.augHom (DirectSum.decompose CE.grading w 0 : A) := by
  induction w using DirectSum.Decomposition.inductionOn CE.grading with
  | zero => simp
  | @homogeneous p a =>
    by_cases hp : p = 0
    · subst hp; rw [DirectSum.decompose_of_mem_same CE.grading a.property]
    · rw [DirectSum.decompose_of_mem_ne CE.grading a.property hp, map_zero,
        ε.eq_zero_of_mem_ne_zero hp a.property]
  | add u v hu hv =>
    simp [map_add, DirectSum.decompose_add, hu, hv]

private lemma diff_mul_mem_augKerSq_of_homogeneous {p : ℤ} {x y : A}
    (hxp : x ∈ CE.grading p) (hx : x ∈ ε.augKer) (hy : y ∈ ε.augKer) :
    CE.diff (x * y) ∈ ε.augKerSq := by
  let genSet : Set A := {z : A | ∃ a ∈ ε.augKer, ∃ b ∈ ε.augKer, a * b = z}
  change CE.diff (x * y) ∈ Submodule.span R genSet
  rw [CE.isDG.leibniz hxp y]
  refine add_mem ?_ ?_
  · exact Submodule.subset_span (s := genSet) ⟨CE.diff x, ε.diff_mem_augKer x, y, hy, rfl⟩
  · rw [Units.smul_def]
    exact zsmul_mem
      (Submodule.subset_span (s := genSet) ⟨x, hx, CE.diff y, ε.diff_mem_augKer y, rfl⟩) _

/-- **Chekanov linearization invariance**: the Chekanov–Eliashberg differential maps `ε.augKerSq`
into `ε.augKerSq`, so $\partial_{\mathrm{CE}}$ linearizes canonically modulo quadratic and
higher-order words in $\ker \varepsilon$. -/
theorem diff_mapsTo_augKerSq {z : A} (hz : z ∈ ε.augKerSq) :
    CE.diff z ∈ ε.augKerSq := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
  rintro _ ⟨x, hx, y, hy, rfl⟩
  let x₀ : A := (DirectSum.decompose CE.grading x 0 : A)
  have hx₀_deg : x₀ ∈ CE.grading 0 := (DirectSum.decompose CE.grading x 0).property
  have hx₀_ker : x₀ ∈ ε.augKer := by
    change ε.augHom x₀ = 0
    rw [← ε.augHom_eq_decompose_zero x]
    exact hx
  have hrem : ∀ w : A,
      CE.diff ((w - (DirectSum.decompose CE.grading w 0 : A)) * y) ∈ ε.augKerSq := by
    intro w
    induction w using DirectSum.Decomposition.inductionOn CE.grading with
    | zero => simp
    | @homogeneous p a =>
      by_cases hp : p = 0
      · subst hp
        rw [DirectSum.decompose_of_mem_same CE.grading a.property, sub_self, zero_mul, map_zero]
        exact zero_mem _
      · rw [DirectSum.decompose_of_mem_ne CE.grading a.property hp, sub_zero]
        exact ε.diff_mul_mem_augKerSq_of_homogeneous a.property
          (ε.eq_zero_of_mem_ne_zero hp a.property) hy
    | add u v hu hv =>
      have hsplit : (u + v - (DirectSum.decompose CE.grading (u + v) 0 : A)) * y =
          (u - (DirectSum.decompose CE.grading u 0 : A)) * y +
            (v - (DirectSum.decompose CE.grading v 0 : A)) * y := by
        simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        noncomm_ring
      rw [hsplit, map_add]
      exact add_mem hu hv
  have hdecomp : x * y = (x - x₀) * y + x₀ * y := by rw [← add_mul, sub_add_cancel]
  rw [hdecomp, map_add]
  exact add_mem (hrem x) (ε.diff_mul_mem_augKerSq_of_homogeneous hx₀_deg hx₀_ker hy)

/-- Augmentation-twisted **Chekanov linearized cochain space** $(\ker \varepsilon) / (\ker
\varepsilon)^2$. -/
abbrev linearizedSpace : Type _ :=
  ε.augKer ⧸ ε.augKerSq.comap ε.augKer.subtype

/-- **Chekanov linearized differential** $\partial_1^\varepsilon \colon (\ker \varepsilon) /
(\ker \varepsilon)^2 \to (\ker \varepsilon) / (\ker \varepsilon)^2$ induced by
$\partial_{\mathrm{CE}}$. -/
def linearizedDiff : ε.linearizedSpace →ₗ[R] ε.linearizedSpace :=
  Submodule.mapQ (ε.augKerSq.comap ε.augKer.subtype) (ε.augKerSq.comap ε.augKer.subtype)
    (CE.diff.restrict fun x _ ↦ ε.diff_mem_augKer x)
    fun ⟨_, _⟩ hx ↦ ε.diff_mapsTo_augKerSq hx

/-- The Chekanov linearized differential squares to zero:
$\partial_1^\varepsilon \circ \partial_1^\varepsilon = 0$. -/
theorem linearizedDiff_sq : ε.linearizedDiff ∘ₗ ε.linearizedDiff = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, linearizedDiff, Submodule.mapQ_apply,
    LinearMap.restrict_apply]
  have hsq : (⟨CE.diff (CE.diff x), ε.diff_mem_augKer (CE.diff x)⟩ : ε.augKer) = 0 := by
    ext; exact CE.isDG.sq_zero x
  rw [hsq, Submodule.Quotient.mk_zero]

/-- **Chekanov linearized Legendrian contact cohomology**
$\mathrm{LCH}^*_\varepsilon(\Lambda) = \ker \partial_1^\varepsilon /
\mathrm{im}\,\partial_1^\varepsilon$. -/
abbrev linearizedCohomology : Type _ :=
  ε.linearizedDiff.homology ε.linearizedDiff_sq

end LegendrianAugmentation

/-- **Stabilized / cusp Legendrian unit-boundary obstruction**: over a nontrivial commutative ring
$R$, if $1 \in \mathrm{im}\,\partial_{\mathrm{CE}}$ ($\exists a \in A,\; \partial_{\mathrm{CE}} a =
1$, as created by a Reidemeister I Legendrian stabilization), then `CE` admits **no**
`LegendrianAugmentation` and its Legendrian contact cohomology algebra vanishes (`Subsingleton`). -/
theorem isEmpty_augmentation_and_subsingleton_cohomology_of_diff_eq_one
    {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]
    (CE : ChekanovEliashbergDGA R A) {a : A} (ha : CE.diff a = 1) :
    IsEmpty (LegendrianAugmentation CE) ∧ Subsingleton CE.contactCohomologyAlgebra := by
  refine ⟨⟨fun ε ↦ ?_⟩, ?_⟩
  · have h01 : (1 : R) = 0 := by
      rw [← map_one ε.augHom, ← ha, ε.comp_diff_eq_zero]
    exact one_ne_zero h01
  · refine subsingleton_of_zero_eq_one ?_
    symm
    change Ideal.Quotient.mk CE.isDG.boundaries.asIdeal (1 : CE.isDG.cycles) = 0
    rw [CE.isDG.quotientMk_eq_zero_iff, CE.isDG.mem_boundaries]
    exact ⟨a, ha⟩

end ChekanovEliashbergDGA

/-! ### 3. Embedded Contact Homology (ECH), Hutchings Index, $U$-Map Capacities, and SFT -/

section EmbeddedContactHomologyAndSFT

/-- Linearized return-map parity of an embedded nondegenerate Reeb orbit in dimension $3$. -/
inductive ReebOrbitParity : Type
  | elliptic
  | hyperbolic
  deriving DecidableEq, Repr

/-- An **ECH generator (orbit set)** $\Theta = \{(\gamma_i, m_i)\}$ on an embedded Reeb orbit index
type `Orb`: a finitely supported multiplicity function $m \colon \mathrm{Orb} \to_0 \mathbb{N}$
subject to Hutchings's hyperbolic parity condition $m(\gamma) \le 1$ on every hyperbolic orbit. -/
structure ECHOrbitSet {Orb : Type*} (parity : Orb → ReebOrbitParity) where
  /-- Finitely supported multiplicity of each embedded Reeb orbit in the orbit set. -/
  mult : Orb →₀ ℕ
  /-- Hyperbolic orbits appear with multiplicity at most $1$ in ECH chain generators. -/
  hyperbolic_le_one : ∀ γ : Orb, parity γ = .hyperbolic → mult γ ≤ 1

namespace ECHOrbitSet

variable {Orb : Type*} {parity : Orb → ReebOrbitParity}

/-- The empty orbit set $\emptyset$ (representing the canonical ECH contact cycle in a
symplectically fillable contact $3$-manifold). -/
def empty (parity : Orb → ReebOrbitParity) : ECHOrbitSet parity where
  mult := 0
  hyperbolic_le_one _ _ := by simp

/-- Symplectic Reeb action $\mathcal{A}(\Theta) = \sum_{\gamma} m(\gamma)\, T(\gamma)$ of an ECH
orbit set with respect to orbit periods `period : Orb → ℝ`. -/
def reebAction (period : Orb → ℝ) (Θ : ECHOrbitSet parity) : ℝ :=
  Θ.mult.sum fun γ m ↦ (m : ℝ) * period γ

@[simp]
theorem reebAction_empty (period : Orb → ℝ) :
    (empty parity).reebAction period = 0 := by
  simp [reebAction, empty]

/-- Nonnegativity and strict positivity of `reebAction` when all embedded Reeb orbits have positive
period $T(\gamma) > 0$. -/
theorem reebAction_nonneg_and_eq_zero_iff {period : Orb → ℝ} (hpos : ∀ γ, 0 < period γ)
    (Θ : ECHOrbitSet parity) :
    0 ≤ Θ.reebAction period ∧ (Θ.reebAction period = 0 ↔ Θ.mult = 0) := by
  have hterm_nn : ∀ γ ∈ Θ.mult.support, 0 ≤ (Θ.mult γ : ℝ) * period γ := fun γ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hpos γ).le
  have hnn : 0 ≤ Θ.reebAction period := by
    rw [reebAction, Finsupp.sum]
    exact Finset.sum_nonneg hterm_nn
  refine ⟨hnn, ⟨fun h0 ↦ ?_, fun hm ↦ by simp [reebAction, hm]⟩⟩
  rw [reebAction, Finsupp.sum] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h0
  ext γ
  by_cases hγ : γ ∈ Θ.mult.support
  · have hmul := hall γ hγ
    rcases mul_eq_zero.mp hmul with hm0 | hp0
    · exact Nat.cast_eq_zero.mp hm0
    · exact absurd hp0 (hpos γ).ne'
  · exact Finsupp.notMem_support_iff.mp hγ

end ECHOrbitSet

/-- **Hutchings ECH index** $I(\Theta_+, \Theta_-; Z) = c_\tau(Z) + Q_\tau(Z) +
\mathrm{CZ}_\tau^I(\Theta_+) - \mathrm{CZ}_\tau^I(\Theta_-)$ for a relative homology class $Z$ with
relative first Chern number $c_\tau$, relative self-intersection $Q_\tau$, and total ECH
Conley–Zehnder terms `czPlus`, `czMinus`. -/
def echIndex (relChern relIntersection czPlus czMinus : ℤ) : ℤ :=
  relChern + relIntersection + czPlus - czMinus

/-- **Cobordism stacking additivity of the Hutchings ECH index**: concatenating relative classes
$(c_1, Q_1)$ from $\Theta_0$ to $\Theta_1$ and $(c_2, Q_2)$ from $\Theta_1$ to $\Theta_2$ cancels
the intermediate boundary term $\mathrm{CZ}_\tau^I(\Theta_1)$ and adds ECH indices. -/
theorem echIndex_cobordism_add (c₁ Q₁ c₂ Q₂ cz₀ cz₁ cz₂ : ℤ) :
    echIndex (c₁ + c₂) (Q₁ + Q₂) cz₀ cz₂ =
      echIndex c₁ Q₁ cz₀ cz₁ + echIndex c₂ Q₂ cz₁ cz₂ := by
  simp only [echIndex]
  ring

/-- **Monotone ECH $U$-map capacity spectrum** $0 = c_0^{\mathrm{ECH}}(Y, \alpha) \le
c_1^{\mathrm{ECH}}(Y, \alpha) \le c_2^{\mathrm{ECH}}(Y, \alpha) \le \cdots$ associated to the
degree-$(-2)$ $U$-map tower on filtered embedded contact homology. -/
structure ECHCapacitySpectrum where
  /-- $k$-th ECH capacity $c_k^{\mathrm{ECH}} \in \mathbb{R}$ ($k \in \mathbb{N}$). -/
  cap : ℕ → ℝ
  /-- Empty-orbit normalization $c_0^{\mathrm{ECH}} = 0$. -/
  cap_zero : cap 0 = 0
  /-- $U$-map step monotonicity $c_k^{\mathrm{ECH}} \le c_{k + 1}^{\mathrm{ECH}}$. -/
  cap_le_succ : ∀ k : ℕ, cap k ≤ cap (k + 1)

namespace ECHCapacitySpectrum

/-- Global monotonicity and nonnegativity of an `ECHCapacitySpectrum`: $0 \le c_j^{\mathrm{ECH}} \le
c_k^{\mathrm{ECH}}$ whenever $j \le k$. -/
theorem monotone_and_nonneg (C : ECHCapacitySpectrum) :
    Monotone C.cap ∧ ∀ k : ℕ, 0 ≤ C.cap k := by
  have hmono : Monotone C.cap := monotone_nat_of_le_succ C.cap_le_succ
  exact ⟨hmono, fun k ↦ C.cap_zero ▸ hmono (Nat.zero_le k)⟩

/-- Positive conformality rescaling of an `ECHCapacitySpectrum` by $r > 0$ (modeling rescaling a
contact form $\alpha \mapsto r \alpha$ or symplectic form $\omega \mapsto r \omega$). -/
def scale (C : ECHCapacitySpectrum) {r : ℝ} (hr : 0 ≤ r) : ECHCapacitySpectrum where
  cap k := r * C.cap k
  cap_zero := by simp [C.cap_zero]
  cap_le_succ k := mul_le_mul_of_nonneg_left (C.cap_le_succ k) hr

/-- **Exact Liouville cobordism ECH capacity obstruction**: if an exact Liouville cobordism from
$(Y_-, \alpha_-)$ to $(Y_+, \alpha_+)$ induces componentwise inequality `C₁.cap k ≤ C₂.cap k`
for all $k$, then any index $k_0$ with $C_2.\mathrm{cap}\ k_0 < C_1.\mathrm{cap}\ k_0$ obstructs the
existence of such a cobordism. -/
theorem not_cobordism_mono_of_lt {C₁ C₂ : ECHCapacitySpectrum} {k₀ : ℕ}
    (hlt : C₂.cap k₀ < C₁.cap k₀) : ¬ ∀ k : ℕ, C₁.cap k ≤ C₂.cap k :=
  fun hle ↦ (hle k₀).not_gt hlt

end ECHCapacitySpectrum

/-- **Symplectic Field Theory (SFT) Koszul-commutative differential graded algebra**: packages an
internally $\mathbb{Z}$-graded `R`-algebra $(A, \mathcal{A}_\bullet, d_{\mathrm{SFT}})$ satisfying
`TauCeti.IsCommDGAlgebra` (graded Leibniz differential $d_{\mathrm{SFT}}^2 = 0$ together with Koszul
graded commutativity $a b = (-1)^{|a||b|} b a$). -/
structure SFTCommDGAlgebra (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- SFT Conley–Zehnder parity/degree $\mathbb{Z}$-grading $\mathcal{A}_p \subseteq A$. -/
  grading : ℤ → Submodule R A
  /-- Internal graded $R$-algebra decomposition on `grading`. -/
  instGraded : GradedAlgebra grading
  /-- SFT differential $d_{\mathrm{SFT}} = \{H_{\mathrm{SFT}}, \cdot\} \colon A \to A$. -/
  diff : A →ₗ[R] A
  /-- Commutative differential graded $R$-algebra axioms (`IsDGAlgebra ∧ IsGradedCommutative`). -/
  isCommDG : IsCommDGAlgebra grading diff

attribute [instance] SFTCommDGAlgebra.instGraded

namespace SFTCommDGAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (S : SFTCommDGAlgebra R A)

/-- Underlying Koszul graded-commutativity of an `SFTCommDGAlgebra`. -/
instance instIsGradedCommutative : IsGradedCommutative S.grading :=
  S.isCommDG.isGradedCommutative

/-- **SFT bad-orbit / fermionic exclusion principle**: when $2$ is invertible in $R$, every
odd-degree homogeneous generator $q_\gamma \in \mathcal{A}_p$ (`Odd p`) satisfies $q_\gamma^2 = 0$,
while the cohomology algebra $H^*(A, d_{\mathrm{SFT}})$ inherits Koszul graded commutativity. -/
theorem odd_generator_sq_eq_zero_and_cohomology_comm [Invertible (2 : R)]
    {p : ℤ} (hp : Odd p) {q : A} (hq : q ∈ S.grading p) :
    q ^ 2 = 0 ∧ IsGradedCommutative S.isCommDG.isDGAlgebra.cohomologyGrading :=
  ⟨sq_eq_zero_of_odd_of_invertible_two hp hq, inferInstance⟩

end SFTCommDGAlgebra

/-- **Nontrivial SFT CDGA witness versus non-commutative Legendrian/matrix DGA**: over every
nontrivial commutative ring $R$, there exists a nontrivial `IsCommDGAlgebra` with nonzero
differential and nonzero degree-$1$ odd generator, whereas `(Matrix (Fin 2) (Fin 2) R, 0)` is a
nontrivial `IsDGAlgebra` that fails Koszul graded commutativity. -/
theorem exists_nontrivial_sft_cdga_and_noncomm_dga_separation.{u} (R : Type u) [CommRing R]
    [Nontrivial R] :
    (∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
        (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A),
        IsCommDGAlgebra 𝒜 d ∧ d ≠ 0 ∧ ∃ x ∈ 𝒜 1, x ≠ 0) ∧
      (IsDGAlgebra (trivialGrading R (Matrix (Fin 2) (Fin 2) R))
          (0 : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R) ∧
        ¬ IsGradedCommutative (trivialGrading R (Matrix (Fin 2) (Fin 2) R))) :=
  ⟨exists_nontrivial_isCommDGAlgebra_ne_zero R,
   (exists_nontrivial_isDGAlgebra_not_isGradedCommutative R).2⟩

end EmbeddedContactHomologyAndSFT

/-! ### 4. Symplectic Capacity Sandwich and Convex Versus Non-Convex Capacity Separation -/

section SymplecticCapacityHierarchy

/-- **Universal normalized Euclidean symplectic capacity sandwich** (under standard Lean axioms):
for every normalized capacity $c$ on $\mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$) and every open
subset $U$, the Gromov width $c_G(U)$ and cylindrical capacity $c_Z(U)$ bracket both $c(U)$ and
$c_{\mathrm{HZ}}(U)$, and all four coincide with $c_{\mathrm{EHZ}}$ at $\pi R^2$ on every open ball
$B^{2n}(R)$ ($R > 0$). -/
theorem normalized_symplecticCapacity_sandwich_and_ball_eq {n : ℕ} [NeZero n]
    {c : SymplecticCapacity n} (hc : c.IsNormalized)
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {R : ℝ} (hR : 0 < R) :
    (gromovWidth n U ≤ c U ∧ c U ≤ cylindricalCapacity n U) ∧
      (gromovWidth n U ≤ hoferZehnderCapacity n U ∧
        hoferZehnderCapacity n U ≤ cylindricalCapacity n U) ∧
      (c (symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) ∧
        hoferZehnderCapacity n (symplecticBall n R) = ehzCapacity (symplecticBall n R)) :=
  ⟨⟨SymplecticCapacity.gromovWidth_le_apply hc hU,
    SymplecticCapacity.apply_le_cylindricalCapacity hc hU⟩,
   ⟨by
      simpa only [hoferZehnderSymplecticCapacity_apply] using
        SymplecticCapacity.gromovWidth_le_apply
          (isNormalized_hoferZehnderSymplecticCapacity n) hU,
    by
      simpa only [hoferZehnderSymplecticCapacity_apply] using
        SymplecticCapacity.apply_le_cylindricalCapacity
          (isNormalized_hoferZehnderSymplecticCapacity n) hU⟩,
   ⟨hc.apply_symplecticBall hR,
     PaperLib.Geometry.Symplectic.hoferZehnderCapacity_symplecticBall_eq_ehzCapacity hR⟩⟩

/-- **Convex symplectic capacity coincidence and sandwich** (proved under standard Lean axioms from
`PaperLib.Geometry.Symplectic.hoferZehnderCapacity_eq_ehzCapacity_of_convex`): on every nonempty,
bounded, open, convex subset $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$), the
Hofer–Zehnder and Ekeland–Hofer–Zehnder capacities coincide and lie between $c_G(U)$ and $c_Z(U)$:
$c_G(U) \le c_{\mathrm{HZ}}(U) = c_{\mathrm{EHZ}}(U) \le c_Z(U)$. -/
theorem convex_hoferZehnder_eq_ehz_sandwich {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U) :
    gromovWidth n U ≤ hoferZehnderCapacity n U ∧
      hoferZehnderCapacity n U = ehzCapacity U ∧
      ehzCapacity U ≤ cylindricalCapacity n U :=
  ⟨by
     simpa only [hoferZehnderSymplecticCapacity_apply] using
       SymplecticCapacity.gromovWidth_le_apply
         (isNormalized_hoferZehnderSymplecticCapacity n) hUopen,
   PaperLib.Geometry.Symplectic.hoferZehnderCapacity_eq_ehzCapacity_of_convex
     hUne hUbdd hUopen hUconv,
   PaperLib.Geometry.Symplectic.ehzCapacity_le_cylindricalCapacity_of_convex
     hUne hUbdd hUopen hUconv⟩

local instance instFactFinrankSphereThreeSCH :
    Fact (Module.finrank ℝ (WithLp 2 (ℂ × ℂ)) = 3 + 1) :=
  ⟨by
    rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
      Complex.finrank_real_complex]⟩

/-- **Sharpness of convexity for capacity coincidence and 3D Reeb orbit existence** (under standard
Lean axioms): on the disconnected planar domain `TauCeti.twoDisjointBallsOne`,
$c_{\mathrm{HZ}} < c_{\mathrm{EHZ}}$, while in $3$-dimensional contact geometry the compact unit
sphere $S^3$ carries closed Reeb orbits whereas noncompact $(\mathbb{R}^3, \alpha_{\mathrm{std}})$
admits none. -/
theorem nonconvex_capacity_gap_and_compactness_reeb_dichotomy :
    hoferZehnderCapacity 1 twoDisjointBallsOne < ehzCapacity twoDisjointBallsOne ∧
      (sphereThreeSymplecticForm.sphereContactForm 3).HasClosedReebOrbit ∧
      ¬ standardContactForm.HasClosedReebOrbit :=
  ⟨PaperLib.Geometry.Symplectic.hoferZehnderCapacity_twoDisjointBallsOne_lt_ehzCapacity,
   hasClosedReebOrbit_sphereThreeContactForm,
   not_hasClosedReebOrbit_standardContactForm⟩

end SymplecticCapacityHierarchy

end PaperLib.Symplectic
