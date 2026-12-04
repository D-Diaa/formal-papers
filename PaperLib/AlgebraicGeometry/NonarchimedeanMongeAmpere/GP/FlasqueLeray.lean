module

public import PaperLib.Topology.Sheaves.GrothendieckVanishing
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic

import Mathlib.Algebra.Homology.ShortComplex.Abelian
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.AffinePushforward
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.CategoryTheory.Abelian.Injective.Resolution

/-!
# Elementary Flasque-Complex Leray Engine and Grothendieck Vanishing

Using only the short exact sequences `0 → Z^q → K^q → B^{q+1} → 0` and `0 → B^q → Z^q → H^q → 0`
of the flasque cochain complex `K^• = g_* I^•` (for an injective resolution `I^•` of a sheaf of
modules `M` along a morphism `g : W ⟶ V`), we establish three consequences in Lean with standard
axioms without
spectral sequences or derived categories:

1. **Affine-base identification**: when `V = Spec R` and every `R^q g_* M` is quasi-coherent,
   `Γ(R^q g_* M, ⊤) ≃ₗ[R] H^q(W, M)`.
2. **Noetherian finiteness transfer**: over a Noetherian ring `R`, if `H^n(W, M)` is finitely
   generated for all `n` and `H^p(V, R^q g_* M)` is finitely generated for all `p ≥ 0, q ≥ 1`,
   then `H^r(V, g_* M)` is finitely generated for all `r ≥ 0`.
3. **Leray Euler characteristic formula**: over a field `k`, when `W` and `V` are Noetherian of
   Krull dimension `≤ d` and every `H^p(V, R^q g_* M)` is finite-dimensional, `H^q(W, M)` is
   finite-dimensional and
   `χ_{≤ d}(W, M) = ∑_{q=0}^d (-1)^q χ_{≤ d}(V, R^q g_* M)`.

We also bridge `PaperLib.Topology.Sheaves.GrothendieckVanishing` to
`Scheme.Modules.Cohomology`, `Scheme.Modules.cohomologyOn`, and `Scheme.Hom.higherDirectImage`.

## Main results

- `AlgebraicGeometry.subsingleton_cohomology_of_topologicalKrullDim_le`
- `AlgebraicGeometry.subsingleton_cohomologyOn_of_topologicalKrullDim_le`
- `AlgebraicGeometry.isZero_higherDirectImage_of_topologicalKrullDim_le`
- `AlgebraicGeometry.higherDirectImageGlobalSectionsLinearEquivCohomology`
- `AlgebraicGeometry.moduleFinite_cohomology_pushforward_of_higherDirectImage`
- `AlgebraicGeometry.finiteDimensional_cohomology_of_higherDirectImage`
- `AlgebraicGeometry.eulerCharBelow_eq_sum_higherDirectImage`
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ZeroObject
open TauCeti.AlgebraicGeometry
open Module (finrank)

namespace AlgebraicGeometry

/-! ### Part 1: Grothendieck Vanishing for Scheme Modules -/

section GrothendieckVanishing

/-- Global Grothendieck vanishing for scheme modules: on a Noetherian scheme of topological Krull
dimension `≤ d`, `H^q(X, M) = 0` for all `q > d`. -/
theorem subsingleton_cohomology_of_topologicalKrullDim_le {X : Scheme.{u}} [NoetherianSpace X]
    {d : ℕ} (hd : topologicalKrullDim X ≤ d) (M : X.Modules) {q : ℕ} (hq : d < q) :
    Subsingleton (Scheme.Modules.Cohomology M q) :=
  @PaperLib.CategoryTheory.Sheaf.subsingleton_H_of_topologicalKrullDim_le X.toTopCat
    ‹NoetherianSpace X› d hd ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) q hq

/-- Local Grothendieck vanishing for scheme modules: on a Noetherian scheme of topological Krull
dimension `≤ d`, `H^q(U, M) = 0` for every open `U` and every `q > d`. -/
theorem subsingleton_cohomologyOn_of_topologicalKrullDim_le {X : Scheme.{u}} [NoetherianSpace X]
    {d : ℕ} (hd : topologicalKrullDim X ≤ d) (M : X.Modules) (U : X.Opens) {q : ℕ} (hq : d < q) :
    Subsingleton (Scheme.Modules.cohomologyOn M q U) :=
  @PaperLib.CategoryTheory.Sheaf.subsingleton_H'_of_topologicalKrullDim_le X.toTopCat
    ‹NoetherianSpace X› d hd ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) U q hq

/-- Higher direct images vanish above the topological Krull dimension of the source. -/
theorem isZero_higherDirectImage_of_topologicalKrullDim_le {W V : Scheme.{u}} (g : W ⟶ V)
    [NoetherianSpace W] {d : ℕ} (hd : topologicalKrullDim W ≤ d) (M : W.Modules) {q : ℕ}
    (hq : d < q) : IsZero ((g.higherDirectImage q).obj M) := by
  cases q with
  | zero => exact absurd hq (Nat.not_lt_zero d)
  | succ q =>
    refine g.isZero_higherDirectImage_succ_of_isBasis M q V.isBasis_affineOpens fun U _ ↦ ?_
    exact subsingleton_cohomologyOn_of_topologicalKrullDim_le hd M (g ⁻¹ᵁ U) hq

end GrothendieckVanishing

/-! ### Part 2: Module Finiteness, Exactness, and Pushforward Global Sections -/

section LinearHelpers

/-- In an exact sequence `M₁ → M₂ → M₃` of modules over a Noetherian ring, if `M₁` and `M₃` are
finitely generated then so is `M₂`. -/
theorem moduleFinite_of_exact_middle {R M₁ M₂ M₃ : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hex : Function.Exact f g)
    [Module.Finite R M₁] [Module.Finite R M₃] : Module.Finite R M₂ := by
  have _ : Module.Finite R (LinearMap.range g) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hex' : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
    exact hex
  exact Module.Finite.of_exact hex' (LinearMap.surjective_rangeRestrict g)

/-- A zero sheaf of modules has subsingleton cohomology in every degree. -/
private lemma subsingleton_cohomology_of_isZero {X : Scheme.{u}} {M : X.Modules} (h : IsZero M)
    (q : ℕ) : Subsingleton (Scheme.Modules.Cohomology M q) :=
  AddCommGrpCat.subsingleton_of_isZero ((Scheme.Modules.cohomologyFunctor X q).map_isZero h)

/-- Sum expansion of `Scheme.Modules.eulerCharBelow`. -/
private lemma eulerCharBelow_eq_sum (k : Type u) [Field k] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of k))] (M : X.Modules) (n : ℕ) :
    Scheme.Modules.eulerCharBelow k X M n =
      ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (finrank k (Scheme.Modules.Cohomology M i) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Scheme.Modules.eulerCharBelow_succ, ih, Finset.sum_range_succ]

/-- Pushforward preserves flasqueness of sheaves of modules. -/
private lemma isFlasque_pushforward {W V : Scheme.{u}} (g : W ⟶ V) (M : W.Modules)
    [M.presheaf.IsFlasque] : ((Scheme.Modules.pushforward g).obj M).presheaf.IsFlasque :=
  TopCat.Presheaf.IsFlasque.pushforward_isFlasque M.presheaf g.base

/-- `H⁰(V, g_* M) ≃ₗ[R] H⁰(W, M)`, naturally in `M`. -/
private noncomputable def pushforwardCohomologyZeroLinearEquiv (R : Type u) [CommRing R]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of R))] [Scheme.Over V (Spec (.of R))]
    (g : W ⟶ V) [g.IsOver (Spec (.of R))] (M : W.Modules) :
    Scheme.Modules.Cohomology ((Scheme.Modules.pushforward g).obj M) 0 ≃ₗ[R]
      Scheme.Modules.Cohomology M 0 :=
  g.cohomologyZeroPushforwardBaseLinearEquiv (R := R) M

private lemma pushforwardCohomologyZeroLinearEquiv_naturality (R : Type u) [CommRing R]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of R))] [Scheme.Over V (Spec (.of R))]
    (g : W ⟶ V) [g.IsOver (Spec (.of R))] {M N : W.Modules} (α : M ⟶ N)
    (x : Scheme.Modules.Cohomology ((Scheme.Modules.pushforward g).obj M) 0) :
    pushforwardCohomologyZeroLinearEquiv R g N
        (Scheme.Modules.cohomologyMapBaseLinear R V ((Scheme.Modules.pushforward g).map α) 0 x) =
      Scheme.Modules.cohomologyMapBaseLinear R W α 0
        (pushforwardCohomologyZeroLinearEquiv R g M x) := by
  dsimp only [pushforwardCohomologyZeroLinearEquiv]
  rw [Scheme.Hom.cohomologyZeroPushforwardBaseLinearEquiv_apply,
    Scheme.Hom.cohomologyZeroPushforwardBaseLinearEquiv_apply]
  apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv R W N).injective
  have h1 := (Scheme.Modules.cohomologyZeroBaseLinearEquiv R W N).apply_symm_apply
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv R V ((Scheme.Modules.pushforward g).obj N)
      (Scheme.Modules.cohomologyMapBaseLinear R V ((Scheme.Modules.pushforward g).map α) 0 x))
  have h2 := Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality R W α
    ((Scheme.Modules.cohomologyZeroBaseLinearEquiv R W M).symm
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv R V ((Scheme.Modules.pushforward g).obj M) x))
  have h3 := (Scheme.Modules.cohomologyZeroBaseLinearEquiv R W M).apply_symm_apply
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv R V ((Scheme.Modules.pushforward g).obj M) x)
  have h4 := Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality R V
    ((Scheme.Modules.pushforward g).map α) x
  exact h1.trans (h4.trans ((congrArg (α.app ⊤) h3.symm).trans h2.symm))

/-- Transport a quotient by a submodule along a linear equivalence. -/
private noncomputable def quotLinearEquivOfLinearEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : Submodule R M) (q : Submodule R N) (e : M ≃ₗ[R] N) (h : p.map e.toLinearMap = q) :
    (M ⧸ p) ≃ₗ[R] (N ⧸ q) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ p q e.toLinearMap (by rw [← Submodule.map_le_iff_le_comap, h]))
    (Submodule.mapQ q p e.symm.toLinearMap (by
      rw [← Submodule.map_le_iff_le_comap, ← h]
      rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz))
    (by
      ext x
      simp)
    (by
      ext x
      simp)

/-- Given submodules `N₁ ≤ N₂ ≤ M`, the natural map `N₂ / N₁ → M / N₁` is injective, the quotient
projection `M / N₁ → M / N₂` is surjective, and they form a short exact sequence. -/
private lemma thirdIso_shortExact {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {N₁ N₂ : Submodule R M} (hle : N₁ ≤ N₂) :
    ∃ (ι : (N₂ ⧸ N₁.comap N₂.subtype) →ₗ[R] (M ⧸ N₁))
      (π : (M ⧸ N₁) →ₗ[R] (M ⧸ N₂)),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  let ι : (N₂ ⧸ N₁.comap N₂.subtype) →ₗ[R] (M ⧸ N₁) :=
    Submodule.liftQ (N₁.comap N₂.subtype) (N₁.mkQ.comp N₂.subtype) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)
  let π : (M ⧸ N₁) →ₗ[R] (M ⧸ N₂) := Submodule.factor hle
  refine ⟨ι, π, ?_, ?_, Submodule.factor_surjective hle⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk (x : M) = (0 : M ⧸ N₁) at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hq
  · intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk x = (0 : M ⧸ N₂) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
    · rintro ⟨q', hq'⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      change Submodule.Quotient.mk (y : M) = Submodule.Quotient.mk x at hq'
      have hsub : (y : M) - x ∈ N₁ := (Submodule.Quotient.eq _).mp hq'
      have hx : x = (y : M) - ((y : M) - x) := by abel
      rw [hx]
      exact sub_mem y.2 (hle hsub)

/-- Given `f : A →ₗ[R] B` and injective `j : B →ₗ[R] C`, `B ⧸ range f` is `R`-linearly equivalent
to `(range j) ⧸ (range (j ∘ₗ f)).comap (range j).subtype`. -/
private noncomputable def rangeQuotEquiv {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) {j : B →ₗ[R] C} (hj : Function.Injective j) :
    (B ⧸ LinearMap.range f) ≃ₗ[R]
      ((LinearMap.range j) ⧸ (LinearMap.range (j.comp f)).comap (LinearMap.range j).subtype) := by
  let eB : B ≃ₗ[R] LinearMap.range j := LinearEquiv.ofInjective j hj
  refine quotLinearEquivOfLinearEquiv (LinearMap.range f)
    ((LinearMap.range (j.comp f)).comap (LinearMap.range j).subtype) eB ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    LinearMap.comp_apply]
  constructor
  · rintro ⟨b, ⟨a, rfl⟩, hbe⟩
    have hjb : j (f a) = y := congrArg Subtype.val hbe
    exact ⟨a, hjb⟩
  · rintro ⟨a, ha⟩
    refine ⟨f a, ⟨a, rfl⟩, Subtype.ext ha⟩

end LinearHelpers

/-! ### Part 3: Flasque-Complex `Z^q / B^q / H^q` Construction -/

section FlasqueComplex

/-- Helper in an abelian category: for any morphism `d : X ⟶ Y`, the short complex
`0 ⟶ kernel d ⟶ X ⟶ Abelian.image d ⟶ 0` is short exact. -/
private lemma shortExact_kernel_image {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (d : X ⟶ Y) :
    (ShortComplex.mk (kernel.ι d) (Abelian.factorThruImage d) (by
      rw [← cancel_mono (Abelian.image.ι d), Category.assoc, Abelian.image.fac,
        kernel.condition, zero_comp])).ShortExact := by
  have hzero : kernel.ι d ≫ Abelian.factorThruImage d = 0 := by
    rw [← cancel_mono (Abelian.image.ι d), Category.assoc, Abelian.image.fac,
      kernel.condition, zero_comp]
  refine ShortComplex.ShortExact.mk ?_
  let hcomp : ShortComplex.mk (kernel.ι d) (Abelian.factorThruImage d) hzero ⟶
      ShortComplex.mk (kernel.ι d) d (kernel.condition d) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := Abelian.image.ι d
      comm₁₂ := by simp
      comm₂₃ := by simp }
  have hex : (ShortComplex.mk (kernel.ι d) d (kernel.condition d)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel d)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono hcomp).mpr hex

/-- Helper in an abelian category: for any `S : ShortComplex C`, `cokernel S.abelianImageToKernel`
is canonically isomorphic to `S.homology`. -/
private noncomputable def cokernelAbelianImageToKernelIsoHomology {C : Type*} [Category* C]
    [Abelian C] (S : ShortComplex C) :
    cokernel S.abelianImageToKernel ≅ S.homology := by
  let f' : S.X₁ ⟶ kernel S.g := kernel.lift S.g S.f S.zero
  have hf'_eq : f' = Abelian.factorThruImage S.f ≫ S.abelianImageToKernel := by
    apply equalizer.hom_ext
    simp [f']
  have hcok : cokernel S.abelianImageToKernel ≅ cokernel f' :=
    { hom := cokernel.desc S.abelianImageToKernel (cokernel.π f') (by
        rw [← cancel_epi (Abelian.factorThruImage S.f), ← Category.assoc, ← hf'_eq,
          cokernel.condition, comp_zero])
      inv := cokernel.desc f' (cokernel.π S.abelianImageToKernel) (by
        rw [hf'_eq, Category.assoc, cokernel.condition, comp_zero])
      hom_inv_id := by
        apply coequalizer.hom_ext
        simp
      inv_hom_id := by
        apply coequalizer.hom_ext
        simp }
  exact hcok ≪≫ S.homologyIsoCokernelLift.symm

/-- For a cochain complex `K` in an abelian category, `kernel (K.d 0 1) ≅ K.homology 0`. -/
private noncomputable def kernelZeroIsoHomologyZero {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) : kernel (K.d 0 1) ≅ K.homology 0 := by
  let S := K.sc' 0 0 1
  have hf0 : S.f = 0 := K.shape 0 0 (by simp)
  have hZ : IsZero (Abelian.image S.f) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← cancel_epi (Abelian.factorThruImage S.f), Category.comp_id,
      comp_zero, ← cancel_mono (Abelian.image.ι S.f), Abelian.image.fac, zero_comp, hf0]
  let hcolim : IsColimit (CokernelCofork.ofπ (f := S.abelianImageToKernel)
      (𝟙 (kernel S.g)) (hZ.eq_of_src _ _)) :=
    CokernelCofork.IsColimit.ofπ (f := S.abelianImageToKernel)
      (𝟙 (kernel S.g)) (hZ.eq_of_src _ _)
      (fun k _ ↦ k) (fun _ _ ↦ Category.id_comp _) (fun _ _ _ hm ↦ by simpa using hm)
  exact (IsColimit.coconePointUniqueUpToIso hcolim (cokernelIsCokernel _)) ≪≫
    cokernelAbelianImageToKernelIsoHomology S ≪≫
    (K.homologyIsoSc' 0 0 1 (by simp) (by simp)).symm

/-- For a cochain complex `K` in an abelian category,
`cokernel (K.sc' q (q + 1) (q + 2)).abelianImageToKernel ≅ K.homology (q + 1)`. -/
private noncomputable def cokernelSuccIsoHomologySucc {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) (q : ℕ) :
    cokernel (K.sc' q (q + 1) (q + 2)).abelianImageToKernel ≅ K.homology (q + 1) :=
  cokernelAbelianImageToKernelIsoHomology (K.sc' q (q + 1) (q + 2)) ≪≫
    (K.homologyIsoSc' q (q + 1) (q + 2) (by simp) (by simp)).symm

/-- For an injective resolution `P` of `M : W.Modules`, `Z_W q := kernel (P.cocomplex.d q (q+1))`
satisfies `Z_W 0 ≅ M` and `0 ⟶ Z_W q ⟶ P.cocomplex.X q ⟶ Z_W (q + 1) ⟶ 0` is short exact. -/
private noncomputable def resolutionCycleIsoZero {W : Scheme.{u}} (M : W.Modules)
    (P : InjectiveResolution M) : M ≅ kernel (P.cocomplex.d 0 1) := by
  have hlim : IsLimit (KernelFork.ofι P.ι₀ P.ι₀_comp_d) :=
    ShortComplex.Exact.fIsKernel P.exact_ι₀
  exact IsLimit.conePointUniqueUpToIso hlim (limit.isLimit _)

private lemma resolutionCycle_shortExact {W : Scheme.{u}} (M : W.Modules)
    (P : InjectiveResolution M) (q : ℕ) :
    (ShortComplex.mk (kernel.ι (P.cocomplex.d q (q + 1)))
      (kernel.lift (P.cocomplex.d (q + 1) (q + 2)) (P.cocomplex.d q (q + 1)) (by simp))
      (by apply equalizer.hom_ext; simp)).ShortExact := by
  have hsc : (ShortComplex.mk (P.cocomplex.d q (q + 1))
      (P.cocomplex.d (q + 1) (q + 2)) (by simp)).Exact := P.exact_succ q
  have _ : Epi (kernel.lift (P.cocomplex.d (q + 1) (q + 2)) (P.cocomplex.d q (q + 1)) (by simp)) :=
    ShortComplex.Exact.epi_kernelLift hsc
  have hzero : kernel.ι (P.cocomplex.d q (q + 1)) ≫
      kernel.lift (P.cocomplex.d (q + 1) (q + 2)) (P.cocomplex.d q (q + 1)) (by simp) = 0 := by
    apply equalizer.hom_ext
    simp
  refine ShortComplex.ShortExact.mk ?_
  let hcomp : ShortComplex.mk (kernel.ι (P.cocomplex.d q (q + 1)))
        (kernel.lift (P.cocomplex.d (q + 1) (q + 2)) (P.cocomplex.d q (q + 1)) (by simp)) hzero ⟶
      ShortComplex.mk (kernel.ι (P.cocomplex.d q (q + 1))) (P.cocomplex.d q (q + 1))
        (kernel.condition _) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι (P.cocomplex.d (q + 1) (q + 2))
      comm₁₂ := by simp
      comm₂₃ := by simp }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono hcomp).mpr
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))

/-- On a scheme `W` over `Spec R`, for an injective resolution `P` of `M`, `H^{q+1}(W, M)` is
`R`-linearly equivalent to `H^0(W, Z_W (q + 1)) / range (H^0(W, P^q) → H^0(W, Z_W (q + 1)))`. -/
private noncomputable def cohomologySuccEquivResolutionQuot (R : Type u) [CommRing R]
    {W : Scheme.{u}} [Scheme.Over W (Spec (.of R))] (M : W.Modules)
    (P : InjectiveResolution M) (q : ℕ) :
    Scheme.Modules.Cohomology M (q + 1) ≃ₗ[R]
      (Scheme.Modules.Cohomology (kernel (P.cocomplex.d (q + 1) (q + 2))) 0 ⧸
        LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R W
          (kernel.lift (P.cocomplex.d (q + 1) (q + 2))
            (P.cocomplex.d q (q + 1)) (by simp)) 0)) := by
  -- First shift `H^{q+1}(W, M) ≃ H^{q+1}(W, Z_W 0) ≃ ... ≃ H^1(W, Z_W q)` by induction on `q`.
  have hshift : ∀ n k : ℕ,
      Nonempty (Scheme.Modules.Cohomology (kernel (P.cocomplex.d k (k + 1))) (n + 1) ≃ₗ[R]
        Scheme.Modules.Cohomology (kernel (P.cocomplex.d (k + n) (k + n + 1))) 1) := by
    intro n
    induction n with
    | zero =>
      intro k
      exact ⟨LinearEquiv.refl R _⟩
    | succ n ih =>
      intro k
      have _ : (P.cocomplex.X k).presheaf.IsFlasque :=
        Scheme.Modules.isFlasque_of_injective (P.cocomplex.X k)
      let e₁ := (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
        R (resolutionCycle_shortExact M P k) n).symm
      obtain ⟨e₂⟩ := ih (k + 1)
      have hidx : k + 1 + n = k + (n + 1) := by omega
      exact ⟨e₁.trans (e₂.trans (Scheme.Modules.cohomologyBaseLinearEquivOfIso R
        (eqToIso (by rw [hidx])) 1))⟩
  have _ : (P.cocomplex.X q).presheaf.IsFlasque :=
    Scheme.Modules.isFlasque_of_injective (P.cocomplex.X q)
  let e0 := Scheme.Modules.cohomologyBaseLinearEquivOfIso R (resolutionCycleIsoZero M P) (q + 1)
  let e1 := (hshift q 0).some
  have h0q : 0 + q = q := Nat.zero_add q
  let e1' := e1.trans (Scheme.Modules.cohomologyBaseLinearEquivOfIso R
    (eqToIso (by rw [h0q])) 1)
  let e2 := (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque
    R (resolutionCycle_shortExact M P q)).symm
  exact e0.trans (e1'.trans e2)

/-- Given `g : W ⟶ V` over `Spec R` and `M : W.Modules`, construct the flasque cochain complex
`K = g_* P.cocomplex` and its cycle/boundary/cohomology objects `Z q`, `B q`, `H q`, together with:
- `hSES1 q`: short exact `0 ⟶ Z q ⟶ K^q ⟶ B (q + 1) ⟶ 0` with `K^q` flasque;
- `hSES2 q`: short exact `0 ⟶ B q ⟶ Z q ⟶ H q ⟶ 0` with `B 0 = 0` and `H q ≅ R^q g_* M`;
- `eE0`: `H^0(W, M) ≃ₗ[R] H^0(V, Z 0)`;
- `hEsucc q`: short exact
  `0 ⟶ H^1(V, Z q) ⟶ H^{q+1}(W, M) ⟶ H^0(V, Z(q+1)) / im H^0(V, B(q+1)) ⟶ 0`. -/
theorem exists_flasque_leray_decomposition (R : Type u) [CommRing R]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of R))] [Scheme.Over V (Spec (.of R))]
    (g : W ⟶ V) [g.IsOver (Spec (.of R))] (M : W.Modules) :
    ∃ (Z B H : ℕ → V.Modules) (K : ℕ → V.Modules)
      (S₁ : ℕ → ShortComplex V.Modules) (S₂ : ℕ → ShortComplex V.Modules),
      (∀ q, (S₁ q).X₁ = Z q ∧ (S₁ q).X₂ = K q ∧ (S₁ q).X₃ = B (q + 1) ∧
        (S₁ q).ShortExact ∧ (K q).presheaf.IsFlasque) ∧
      (∀ q, (S₂ q).X₁ = B q ∧ (S₂ q).X₂ = Z q ∧ (S₂ q).X₃ = H q ∧ (S₂ q).ShortExact) ∧
      IsZero (B 0) ∧
      (∀ q, Nonempty (H q ≅ (g.higherDirectImage q).obj M)) ∧
      Nonempty (Scheme.Modules.Cohomology M 0 ≃ₗ[R] Scheme.Modules.Cohomology (Z 0) 0) ∧
      (∀ q, ∃ (ι : Scheme.Modules.Cohomology (Z q) 1 →ₗ[R]
          Scheme.Modules.Cohomology M (q + 1))
        (π : Scheme.Modules.Cohomology M (q + 1) →ₗ[R]
          (Scheme.Modules.Cohomology (S₂ (q + 1)).X₂ 0 ⧸
            LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R V (S₂ (q + 1)).f 0))),
        Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π) := by
  have _ : (Scheme.Modules.pushforward g).Additive :=
    (Scheme.Modules.pushforward g).additive_of_preserves_binary_products
  let P := injectiveResolution M
  let Kc : CochainComplex V.Modules ℕ :=
    ((Scheme.Modules.pushforward g).mapHomologicalComplex _).obj P.cocomplex
  let Z : ℕ → V.Modules := fun q ↦ kernel (Kc.d q (q + 1))
  let B : ℕ → V.Modules := fun q ↦ match q with
    | 0 => 0
    | q + 1 => Abelian.image (Kc.d q (q + 1))
  let S₁ : ∀ q, ShortComplex V.Modules := fun q ↦
    ShortComplex.mk (kernel.ι (Kc.d q (q + 1))) (Abelian.factorThruImage (Kc.d q (q + 1)))
      (by
        rw [← cancel_mono (Abelian.image.ι (Kc.d q (q + 1))), Category.assoc, Abelian.image.fac,
          kernel.condition, zero_comp])
  let jB : ∀ q, B q ⟶ Z q := fun q ↦ match q with
    | 0 => 0
    | q + 1 => (Kc.sc' q (q + 1) (q + 2)).abelianImageToKernel
  let H : ℕ → V.Modules := fun q ↦ match q with
    | 0 => Z 0
    | q + 1 => cokernel (jB (q + 1))
  let S₂ : ∀ q, ShortComplex V.Modules := fun q ↦ match q with
    | 0 => ShortComplex.mk (0 : (0 : V.Modules) ⟶ Z 0) (𝟙 (Z 0)) (by simp)
    | q + 1 => ShortComplex.mk (jB (q + 1)) (cokernel.π (jB (q + 1))) (cokernel.condition _)
  refine ⟨Z, B, H, fun q ↦ Kc.X q, S₁, S₂, ?_, ?_, isZero_zero _, ?_, ?_, ?_⟩
  · intro q
    have _ : (P.cocomplex.X q).presheaf.IsFlasque :=
      Scheme.Modules.isFlasque_of_injective (P.cocomplex.X q)
    exact ⟨rfl, rfl, rfl, shortExact_kernel_image (Kc.d q (q + 1)),
      isFlasque_pushforward g (P.cocomplex.X q)⟩
  · intro q
    cases q with
    | zero =>
      have _ : Mono (0 : (0 : V.Modules) ⟶ Z 0) :=
        ⟨fun a b _ ↦ (isZero_zero V.Modules).eq_of_tgt a b⟩
      let hcok0 : IsColimit (CokernelCofork.ofπ (f := (0 : (0 : V.Modules) ⟶ Z 0))
          (𝟙 (Z 0)) (by simp)) :=
        CokernelCofork.IsColimit.ofπ (f := (0 : (0 : V.Modules) ⟶ Z 0))
          (𝟙 (Z 0)) (by simp)
          (fun k _ ↦ k) (fun _ _ ↦ Category.id_comp _) (fun _ _ _ hm ↦ by simpa using hm)
      exact ⟨rfl, rfl, rfl, ShortComplex.ShortExact.mk
        (ShortComplex.exact_of_g_is_cokernel _ hcok0)⟩
    | succ q =>
      have _ : Mono (jB (q + 1)) := inferInstanceAs
        (Mono (Kc.sc' q (q + 1) (q + 2)).abelianImageToKernel)
      exact ⟨rfl, rfl, rfl, ShortComplex.ShortExact.mk
        (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))⟩
  · intro q
    cases q with
    | zero =>
      exact ⟨kernelZeroIsoHomologyZero Kc ≪≫
        (P.isoRightDerivedObj (Scheme.Modules.pushforward g) 0).symm⟩
    | succ q =>
      exact ⟨cokernelSuccIsoHomologySucc Kc q ≪≫
        (P.isoRightDerivedObj (Scheme.Modules.pushforward g) (q + 1)).symm⟩
  · -- `H^0(W, M) ≃ H^0(V, Z 0)`
    let eZ0 : (Scheme.Modules.pushforward g).obj (kernel (P.cocomplex.d 0 1)) ≅ Z 0 :=
      PreservesKernel.iso (Scheme.Modules.pushforward g) (P.cocomplex.d 0 1)
    let eM : (Scheme.Modules.pushforward g).obj M ≅ Z 0 :=
      (Scheme.Modules.pushforward g).mapIso (resolutionCycleIsoZero M P) ≪≫ eZ0
    exact ⟨(pushforwardCohomologyZeroLinearEquiv R g M).symm.trans
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso R eM 0)⟩
  · -- `0 → H^1(V, Z q) → H^{q+1}(W, M) → H^0(V, Z(q+1)) / im H^0(V, B(q+1)) → 0`
    intro q
    let d_W := kernel.lift (P.cocomplex.d (q + 1) (q + 2)) (P.cocomplex.d q (q + 1)) (by simp)
    let d_V : Kc.X q ⟶ Z (q + 1) := (S₁ q).g ≫ (S₂ (q + 1)).f
    let eZq1 : (Scheme.Modules.pushforward g).obj (kernel (P.cocomplex.d (q + 1) (q + 2))) ≅
        Z (q + 1) :=
      PreservesKernel.iso (Scheme.Modules.pushforward g) (P.cocomplex.d (q + 1) (q + 2))
    have hd_comm : (Scheme.Modules.pushforward g).map d_W ≫ eZq1.hom = d_V := by
      apply equalizer.hom_ext
      rw [Category.assoc]
      change (Scheme.Modules.pushforward g).map d_W ≫ eZq1.hom ≫
        kernel.ι ((Scheme.Modules.pushforward g).map (P.cocomplex.d (q + 1) (q + 2))) =
        d_V ≫ kernel.ι (Kc.d (q + 1) (q + 2))
      rw [PreservesKernel.iso_hom, kernelComparison_comp_ι,
        ← Functor.map_comp, kernel.lift_ι]
      let S := Kc.sc' q (q + 1) (q + 2)
      change S.f = (Abelian.factorThruImage S.f ≫ S.abelianImageToKernel) ≫ kernel.ι S.g
      rw [Category.assoc, ShortComplex.abelianImageToKernel_comp_kernel_ι, Abelian.image.fac]
    -- Transport `H^{q+1}(W, M)` to `H^0(V, Z(q+1)) / range (H^0(d_V))`.
    let eH0Z : Scheme.Modules.Cohomology (kernel (P.cocomplex.d (q + 1) (q + 2))) 0 ≃ₗ[R]
        Scheme.Modules.Cohomology (Z (q + 1)) 0 :=
      (pushforwardCohomologyZeroLinearEquiv R g _).symm.trans
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso R eZq1 0)
    let eH0K : Scheme.Modules.Cohomology (P.cocomplex.X q) 0 ≃ₗ[R]
        Scheme.Modules.Cohomology (Kc.X q) 0 :=
      (pushforwardCohomologyZeroLinearEquiv R g _).symm
    have hcomm_H0 : ∀ x, eH0Z (Scheme.Modules.cohomologyMapBaseLinear R W d_W 0 x) =
        Scheme.Modules.cohomologyMapBaseLinear R V d_V 0 (eH0K x) := by
      intro x
      dsimp only [eH0Z, eH0K, LinearEquiv.trans_apply]
      have hnat := pushforwardCohomologyZeroLinearEquiv_naturality R g d_W
        ((pushforwardCohomologyZeroLinearEquiv R g (P.cocomplex.X q)).symm x)
      rw [LinearEquiv.apply_symm_apply] at hnat
      rw [← hnat, LinearEquiv.symm_apply_apply,
        Scheme.Modules.cohomologyBaseLinearEquivOfIso_apply, ← LinearMap.comp_apply,
        ← Scheme.Modules.cohomologyMapBaseLinear_comp, hd_comm]
    have hmap_range : (LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R W d_W 0)).map
        eH0Z.toLinearMap =
        LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R V d_V 0) := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨eH0K x, (hcomm_H0 x).symm⟩
      · rintro ⟨z, rfl⟩
        refine ⟨_, ⟨eH0K.symm z, rfl⟩, ?_⟩
        rw [hcomm_H0, LinearEquiv.apply_symm_apply]
    let eE : Scheme.Modules.Cohomology M (q + 1) ≃ₗ[R]
        (Scheme.Modules.Cohomology (Z (q + 1)) 0 ⧸
          LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R V d_V 0)) :=
      (cohomologySuccEquivResolutionQuot R M P q).trans
        (quotLinearEquivOfLinearEquiv _ _ eH0Z hmap_range)
    -- Apply Third Isomorphism Theorem to `range (H^0(d_V)) ≤ range (H^0((S₂ (q+1)).f))`.
    let fB := Scheme.Modules.cohomologyMapBaseLinear R V (S₁ q).g 0
    let jZ := Scheme.Modules.cohomologyMapBaseLinear R V (S₂ (q + 1)).f 0
    have hdV_lin : Scheme.Modules.cohomologyMapBaseLinear R V d_V 0 = jZ.comp fB :=
      Scheme.Modules.cohomologyMapBaseLinear_comp R V (S₁ q).g (S₂ (q + 1)).f 0
    have hle : LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R V d_V 0) ≤
        LinearMap.range jZ := by
      rw [hdV_lin]
      exact LinearMap.range_comp_le_range fB jZ
    have _ : Mono (S₂ (q + 1)).f := inferInstanceAs
      (Mono (Kc.sc' q (q + 1) (q + 2)).abelianImageToKernel)
    have hjZ_inj : Function.Injective jZ := by
      rw [show (jZ : _ → _) = Scheme.Modules.cohomologyMap (S₂ (q + 1)).f 0 from
        Scheme.Modules.coe_cohomologyMapBaseLinear R V (S₂ (q + 1)).f 0]
      exact Scheme.Modules.cohomologyMap_injective (S₂ (q + 1)).f
    obtain ⟨ι₃, π₃, hι₃, hex₃, hπ₃⟩ := thirdIso_shortExact hle
    have _ : (P.cocomplex.X q).presheaf.IsFlasque :=
      Scheme.Modules.isFlasque_of_injective (P.cocomplex.X q)
    have _ : (S₁ q).X₂.presheaf.IsFlasque := isFlasque_pushforward g (P.cocomplex.X q)
    let eH1Z : Scheme.Modules.Cohomology (Z q) 1 ≃ₗ[R]
        (Scheme.Modules.Cohomology (B (q + 1)) 0 ⧸ LinearMap.range fB) :=
      (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque
        R (shortExact_kernel_image (Kc.d q (q + 1)))).symm
    let eQuot : (Scheme.Modules.Cohomology (B (q + 1)) 0 ⧸ LinearMap.range fB) ≃ₗ[R]
        ((LinearMap.range jZ) ⧸
          (LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R V d_V 0)).comap
            (LinearMap.range jZ).subtype) :=
      (rangeQuotEquiv fB hjZ_inj).trans (Submodule.quotEquivOfEq _ _ (by rw [hdV_lin]))
    let ι := eE.symm.toLinearMap.comp (ι₃.comp (eQuot.toLinearMap.comp eH1Z.toLinearMap))
    let π := π₃.comp eE.toLinearMap
    refine ⟨ι, π, ?_, ?_, hπ₃.comp eE.surjective⟩
    · exact eE.symm.injective.comp (hι₃.comp (eQuot.injective.comp eH1Z.injective))
    · intro x
      change π₃ (eE x) = 0 ↔ _
      rw [hex₃ (eE x)]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨eH1Z.symm (eQuot.symm y), ?_⟩
        change eE.symm (ι₃ (eQuot (eH1Z (eH1Z.symm (eQuot.symm y))))) = x
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hy,
          LinearEquiv.symm_apply_apply]
      · rintro ⟨z, rfl⟩
        exact ⟨eQuot (eH1Z z), by
          change ι₃ (eQuot (eH1Z z)) = eE (eE.symm (ι₃ (eQuot (eH1Z z))))
          rw [LinearEquiv.apply_symm_apply]⟩

end FlasqueComplex

/-! ### Part 4: The Three Consequences of the Flasque-Complex Engine -/

section Consequences

/-- Existence of the affine-base `R`-linear equivalence `Γ(R^q g_* M, ⊤) ≃ₗ[R] H^q(W, M)`. -/
private lemma nonempty_higherDirectImageGlobalSectionsLinearEquivCohomology (R : Type u)
    [CommRing R] {W : Scheme.{u}} [Scheme.Over W (Spec (.of R))] (M : W.Modules)
    (hqc : ∀ q, (((W ↘ Spec (.of R)).higherDirectImage q).obj M).IsQuasicoherent) (q : ℕ) :
    Nonempty (Γ(((W ↘ Spec (.of R)).higherDirectImage q).obj M, ⊤) ≃ₗ[R]
      Scheme.Modules.Cohomology M q) := by
  let g := W ↘ Spec (.of R)
  have _ : g.IsOver (Spec (.of R)) := ⟨Category.comp_id g⟩
  obtain ⟨Z, B, H, K, S₁, S₂, hS₁, hS₂, hB0, hHiso, hE0, hEsucc⟩ :=
    exists_flasque_leray_decomposition R g M
  -- Every `H q` is quasi-coherent on `Spec R`, hence acyclic in positive degrees.
  have hH_acyc : ∀ q p, Subsingleton (Scheme.Modules.Cohomology (H q) (p + 1)) := fun q p ↦ by
    have _ := hqc q
    have _ : (H q).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (Spec (.of R)).ringCatSheaf).prop_of_iso
        (hHiso q).some.symm inferInstance
    exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (H q) p
  -- Induction on `q`: `H^{p+1}(Spec R, Z q) = 0` for all `p`.
  have hZ_acyc : ∀ q p, Subsingleton (Scheme.Modules.Cohomology (Z q) (p + 1)) := by
    intro q
    induction q with
    | zero =>
      intro p
      have hB0_zero : Subsingleton (Scheme.Modules.Cohomology (B 0) (p + 1)) :=
        subsingleton_cohomology_of_isZero hB0 (p + 1)
      have ⟨hX1, hX2, hX3, hEx⟩ := hS₂ 0
      exact hX2 ▸ Scheme.Modules.subsingleton_cohomology_X₂ hEx (p + 1)
        (hX1.symm ▸ hB0_zero) (hX3.symm ▸ hH_acyc 0 p)
    | succ q ih =>
      intro p
      have ⟨h1X1, h1X2, h1X3, h1Ex, h1Fl⟩ := hS₁ q
      have _ : (S₁ q).X₂.presheaf.IsFlasque := h1X2.symm ▸ h1Fl
      have hB_acyc : Subsingleton (Scheme.Modules.Cohomology (B (q + 1)) (p + 1)) := by
        have e := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
          R h1Ex p
        exact h1X3 ▸ e.subsingleton_congr.mpr (h1X1.symm ▸ ih (p + 1))
      have ⟨hX1, hX2, hX3, hEx⟩ := hS₂ (q + 1)
      exact hX2 ▸ Scheme.Modules.subsingleton_cohomology_X₂ hEx (p + 1)
        (hX1.symm ▸ hB_acyc) (hX3.symm ▸ hH_acyc (q + 1) p)
  -- Now construct `Γ(R^q g_* M, ⊤) ≃ₗ[R] H^0(Spec R, H q) ≃ₗ[R] H^q(W, M)`.
  let eΓ : Γ((g.higherDirectImage q).obj M, ⊤) ≃ₗ[R] Scheme.Modules.Cohomology (H q) 0 :=
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Spec (.of R)) _).symm.trans
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso R (hHiso q).some.symm 0)
  cases q with
  | zero =>
    have ⟨hX1, hX2, hX3, hEx⟩ := hS₂ 0
    have hB0_0 : Subsingleton (Scheme.Modules.Cohomology (B 0) 0) :=
      subsingleton_cohomology_of_isZero hB0 0
    have hB0_1 : Subsingleton (Scheme.Modules.Cohomology (B 0) 1) :=
      subsingleton_cohomology_of_isZero hB0 1
    have hex0 : Function.Exact
        (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R)) (S₂ 0).f 0)
        (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R)) (S₂ 0).g 0) := by
      rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
      exact Scheme.Modules.exact_cohomologyMap_cohomologyMap hEx 0
    have hbij : Function.Bijective (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R))
        (S₂ 0).g 0) := by
      refine ⟨?_, ?_⟩
      · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        obtain ⟨y, hy⟩ := (hex0 x).mp hx
        have _ : Subsingleton (Scheme.Modules.Cohomology (S₂ 0).X₁ 0) := hX1.symm ▸ hB0_0
        rw [← hy, Subsingleton.elim y 0, map_zero]
        exact Submodule.zero_mem _
      · intro y
        obtain ⟨x, hx⟩ := Scheme.Modules.cohomologyMap_surjective hEx 0 1 rfl
          (hX1.symm ▸ hB0_1) y
        refine ⟨x, ?_⟩
        rw [show (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R)) (S₂ 0).g 0 x) =
          Scheme.Modules.cohomologyMap (S₂ 0).g 0 x from
          congrFun (Scheme.Modules.coe_cohomologyMapBaseLinear R (Spec (.of R)) (S₂ 0).g 0) x]
        exact hx
    let eZH : Scheme.Modules.Cohomology (Z 0) 0 ≃ₗ[R] Scheme.Modules.Cohomology (H 0) 0 :=
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso R (eqToIso hX2.symm) 0).trans <|
        (LinearEquiv.ofBijective _ hbij).trans
          (Scheme.Modules.cohomologyBaseLinearEquivOfIso R (eqToIso hX3) 0)
    exact ⟨eΓ.trans (eZH.symm.trans hE0.some.symm)⟩
  | succ q =>
    have ⟨h1X1, h1X2, h1X3, h1Ex, h1Fl⟩ := hS₁ q
    have _ : (S₁ q).X₂.presheaf.IsFlasque := h1X2.symm ▸ h1Fl
    have hB1 : Subsingleton (Scheme.Modules.Cohomology (B (q + 1)) 1) := by
      have e := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
        R h1Ex 0
      exact h1X3 ▸ e.subsingleton_congr.mpr (h1X1.symm ▸ hZ_acyc q 1)
    have ⟨hX1, _, hX3, hEx⟩ := hS₂ (q + 1)
    -- `H^0((S₂ (q+1)).X₂) / range (H^0((S₂ (q+1)).f)) ≃ₗ[R] H^0(H(q+1))`
    let gH0 := Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R)) (S₂ (q + 1)).g 0
    have hgH0_surj : Function.Surjective gH0 := fun y ↦ by
      obtain ⟨x, hx⟩ := Scheme.Modules.cohomologyMap_surjective hEx 0 1 rfl
        (hX1.symm ▸ hB1) y
      refine ⟨x, ?_⟩
      rw [show gH0 x = Scheme.Modules.cohomologyMap (S₂ (q + 1)).g 0 x from
        congrFun (Scheme.Modules.coe_cohomologyMapBaseLinear R (Spec (.of R))
          (S₂ (q + 1)).g 0) x]
      exact hx
    have hex0 : Function.Exact
        (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R)) (S₂ (q + 1)).f 0) gH0 := by
      rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
      exact Scheme.Modules.exact_cohomologyMap_cohomologyMap hEx 0
    have hker : LinearMap.ker gH0 =
        LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R))
          (S₂ (q + 1)).f 0) := hex0.linearMap_ker_eq
    let eQH : (Scheme.Modules.Cohomology (S₂ (q + 1)).X₂ 0 ⧸
        LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R))
          (S₂ (q + 1)).f 0)) ≃ₗ[R] Scheme.Modules.Cohomology (H (q + 1)) 0 :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans <|
        (gH0.quotKerEquivOfSurjective hgH0_surj).trans
          (Scheme.Modules.cohomologyBaseLinearEquivOfIso R (eqToIso hX3) 0)
    -- `H^{q+1}(W, M) ≃ₗ[R] H^0((S₂(q+1)).X₂) / range (H^0((S₂(q+1)).f))` since `H^1(Z q) = 0`.
    obtain ⟨ι, π, _, hex, hπ_surj⟩ := hEsucc q
    have _ : Subsingleton (Scheme.Modules.Cohomology (Z q) 1) := hZ_acyc q 0
    have hπ_inj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨y, rfl⟩ := (hex x).mp hx
      rw [Subsingleton.elim y 0, map_zero]
      exact Submodule.zero_mem _
    let eEQ : Scheme.Modules.Cohomology M (q + 1) ≃ₗ[R]
        (Scheme.Modules.Cohomology (S₂ (q + 1)).X₂ 0 ⧸
          LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R (Spec (.of R))
            (S₂ (q + 1)).f 0)) :=
      LinearEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
    exact ⟨eΓ.trans (eQH.symm.trans eEQ.symm)⟩

/-- **Consequence 1 (Affine-base identification)**: For a scheme `W` over `Spec R` and a sheaf of
modules `M` on `W` whose higher direct images `R^q (W ↘ Spec R)_* M` are all quasi-coherent,
`Γ(R^q (W ↘ Spec R)_* M, ⊤)` is `R`-linearly equivalent to `H^q(W, M)`. -/
noncomputable def higherDirectImageGlobalSectionsLinearEquivCohomology (R : Type u) [CommRing R]
    {W : Scheme.{u}} [Scheme.Over W (Spec (.of R))] (M : W.Modules)
    (hqc : ∀ q, (((W ↘ Spec (.of R)).higherDirectImage q).obj M).IsQuasicoherent) (q : ℕ) :
    Γ(((W ↘ Spec (.of R)).higherDirectImage q).obj M, ⊤) ≃ₗ[R]
      Scheme.Modules.Cohomology M q :=
  (nonempty_higherDirectImageGlobalSectionsLinearEquivCohomology R M hqc q).some

/-- **Consequence 2 (Noetherian finiteness transfer)**: over a Noetherian ring `R`, for any
`Spec R`-morphism `g : W ⟶ V` and `M : W.Modules`, if `H^n(W, M)` is finitely generated over `R`
for all `n` and `H^p(V, R^q g_* M)` is finitely generated over `R` for all `p ≥ 0, q ≥ 1`, then
`H^r(V, g_* M)` is finitely generated over `R` for all `r ≥ 0`. -/
theorem moduleFinite_cohomology_pushforward_of_higherDirectImage (R : Type u) [CommRing R]
    [IsNoetherianRing R] {W V : Scheme.{u}} [Scheme.Over W (Spec (.of R))]
    [Scheme.Over V (Spec (.of R))] (g : W ⟶ V) [g.IsOver (Spec (.of R))] (M : W.Modules)
    (hW : ∀ n, Module.Finite R (Scheme.Modules.Cohomology M n))
    (hR : ∀ q, 1 ≤ q → ∀ p,
      Module.Finite R (Scheme.Modules.Cohomology ((g.higherDirectImage q).obj M) p)) :
    ∀ r, Module.Finite R (Scheme.Modules.Cohomology ((Scheme.Modules.pushforward g).obj M) r) := by
  obtain ⟨Z, B, H, K, S₁, S₂, hS₁, hS₂, hB0, hHiso, hE0, hEsucc⟩ :=
    exists_flasque_leray_decomposition R g M
  have hHfin : ∀ q, 1 ≤ q → ∀ p, Module.Finite R (Scheme.Modules.Cohomology (H q) p) := by
    intro q hq p
    have _ := hR q hq p
    exact Module.Finite.equiv
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso R (hHiso q).some p).symm
  -- Core 5-line induction on `r ≥ 1`: `Module.Finite R (H^r(V, Z q))` for ALL `q : ℕ`.
  have hZpos : ∀ r q, Module.Finite R (Scheme.Modules.Cohomology (Z q) (r + 1)) := by
    intro r
    induction r with
    | zero =>
      intro q
      obtain ⟨ι, _, hι_inj, _, _⟩ := hEsucc q
      have _ := hW (q + 1)
      have _ : Module.Finite R (LinearMap.range ι) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      exact Module.Finite.equiv (LinearEquiv.ofInjective ι hι_inj).symm
    | succ r ih =>
      intro q
      have ⟨h1X1, h1X2, h1X3, h1Ex, h1Fl⟩ := hS₁ q
      have _ : (S₁ q).X₂.presheaf.IsFlasque := h1X2.symm ▸ h1Fl
      have e := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
        R h1Ex r
      have hBfin : Module.Finite R (Scheme.Modules.Cohomology (B (q + 1)) (r + 1)) := by
        have ⟨h2X1, h2X2, h2X3, h2Ex⟩ := hS₂ (q + 1)
        have hex : Function.Exact
            (Scheme.Modules.cohomologyδBaseLinear R V h2Ex r (r + 1) rfl)
            (Scheme.Modules.cohomologyMapBaseLinear R V (S₂ (q + 1)).f (r + 1)) := by
          simpa only [Scheme.Modules.coe_cohomologyδBaseLinear,
            Scheme.Modules.coe_cohomologyMapBaseLinear] using
            Scheme.Modules.exact_cohomologyδ_cohomologyMap h2Ex r (r + 1) rfl
        have _ : Module.Finite R (Scheme.Modules.Cohomology (S₂ (q + 1)).X₃ r) :=
          h2X3.symm ▸ hHfin (q + 1) (Nat.succ_le_succ (Nat.zero_le q)) r
        have _ : Module.Finite R (Scheme.Modules.Cohomology (S₂ (q + 1)).X₂ (r + 1)) :=
          h2X2.symm ▸ ih (q + 1)
        have hfin := moduleFinite_of_exact_middle hex
        exact h2X1 ▸ hfin
      have hZfin : Module.Finite R (Scheme.Modules.Cohomology (S₁ q).X₁ (r + 2)) := by
        have _ : Module.Finite R (Scheme.Modules.Cohomology (S₁ q).X₃ (r + 1)) := h1X3.symm ▸ hBfin
        exact Module.Finite.equiv e
      exact h1X1 ▸ hZfin
  -- Now compare `Z 0 ≅ H 0 ≅ R^0 g_* M ≅ g_* M`.
  have e0 : Z 0 ≅ (Scheme.Modules.pushforward g).obj M := by
    have ⟨hX1, hX2, hX3, hEx⟩ := hS₂ 0
    have hZ1 : IsZero (S₂ 0).X₁ := IsZero.of_iso hB0 (eqToIso hX1)
    have hIsoG : IsIso (S₂ 0).g := hEx.isIso_g_iff.mpr hZ1
    exact (eqToIso hX2.symm) ≪≫ asIso (S₂ 0).g ≪≫
      (eqToIso hX3) ≪≫ (hHiso 0).some ≪≫ (g.higherDirectImageZeroIso.app M)
  intro r
  cases r with
  | zero =>
    have _ := hW 0
    have _ : Module.Finite R (Scheme.Modules.Cohomology (Z 0) 0) :=
      Module.Finite.equiv hE0.some
    exact Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso R e0 0)
  | succ r =>
    have _ := hZpos r 0
    exact Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso R e0 (r + 1))

/-- Alternating dimension count in a short exact sequence `0 ⟶ B ⟶ Z ⟶ H ⟶ 0` on a scheme `V`
over a field `k` with `H^{d+1}(V, B) = 0`: the `k`-dimension of `H^0(Z) / im H^0(B)` equals
`χ_{≤ d}(V, H) + α(Z) - α(B)` where `α(F) = ∑_{p < d} (-1)^p dim H^{p+1}(V, F)`. -/
private lemma finrank_quot_zero_eq_eulerChar_add_sub {k : Type u} [Field k] {V : Scheme.{u}}
    [Scheme.Over V (Spec (.of k))] {S : ShortComplex V.Modules} (hS : S.ShortExact)
    (d : ℕ)
    (hB : ∀ p, 1 ≤ p → p ≤ d → FiniteDimensional k (Scheme.Modules.Cohomology S.X₁ p))
    (hZ : ∀ p, 1 ≤ p → p ≤ d → FiniteDimensional k (Scheme.Modules.Cohomology S.X₂ p))
    (hH : ∀ p, p ≤ d → FiniteDimensional k (Scheme.Modules.Cohomology S.X₃ p))
    (hvan : Subsingleton (Scheme.Modules.Cohomology S.X₁ (d + 1))) :
    let Q := Scheme.Modules.Cohomology S.X₂ 0 ⧸
      LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k V S.f 0)
    (finrank k Q : ℤ) =
      Scheme.Modules.eulerCharBelow k V S.X₃ (d + 1) +
        (∑ p ∈ Finset.range d,
          (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology S.X₂ (p + 1)) : ℤ)) -
        (∑ p ∈ Finset.range d,
          (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology S.X₁ (p + 1)) : ℤ)) := by
  intro Q
  -- First prove the truncated telescoping identity for every `n ≤ d`:
  -- `dim Q - χ_{≤ n}(H) - ∑_{p < n} (-1)^p (h^{p+1}(Z) - h^{p+1}(B)) = (-1)^n dim im(δ_n)`
  have htel : ∀ n ≤ d,
      (finrank k Q : ℤ) - Scheme.Modules.eulerCharBelow k V S.X₃ (n + 1) -
        (∑ p ∈ Finset.range n,
          (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology S.X₂ (p + 1)) : ℤ)) +
        (∑ p ∈ Finset.range n,
          (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology S.X₁ (p + 1)) : ℤ)) =
        (-1 : ℤ) ^ (n + 1) *
          (finrank k (LinearMap.range
            (Scheme.Modules.cohomologyδBaseLinear k V hS n (n + 1) rfl)) : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro _
      have _ := hH 0 (Nat.zero_le d)
      let g0 := Scheme.Modules.cohomologyMapBaseLinear k V S.g 0
      let δ0 := Scheme.Modules.cohomologyδBaseLinear k V hS 0 1 rfl
      have hex_fg0 : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k V S.f 0) g0 := by
        rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
        exact Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 0
      have hker_g0 : LinearMap.ker g0 =
          LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k V S.f 0) :=
        hex_fg0.linearMap_ker_eq
      have eQ : Q ≃ₗ[k] LinearMap.range g0 :=
        (Submodule.quotEquivOfEq _ _ hker_g0.symm).trans g0.quotKerEquivRange
      have hex0 : Function.Exact g0 δ0 :=
        Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k V hS 0
      have hdimH0 : finrank k (Scheme.Modules.Cohomology S.X₃ 0) =
          finrank k (LinearMap.range δ0) + finrank k (LinearMap.range g0) := by
        rw [← LinearMap.finrank_range_add_finrank_ker δ0, hex0.linearMap_ker_eq]
      rw [eQ.finrank_eq, Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero,
        Finset.sum_range_zero, Finset.sum_range_zero, hdimH0]
      push_cast
      ring
    | succ n ih =>
      intro hn
      have ih' := ih (Nat.le_of_succ_le hn)
      have _ := hB (n + 1) (Nat.succ_pos n) hn
      have _ := hZ (n + 1) (Nat.succ_pos n) hn
      have _ := hH (n + 1) hn
      let f1 := Scheme.Modules.cohomologyMapBaseLinear k V S.f (n + 1)
      let g1 := Scheme.Modules.cohomologyMapBaseLinear k V S.g (n + 1)
      let δ0 := Scheme.Modules.cohomologyδBaseLinear k V hS n (n + 1) rfl
      let δ1 := Scheme.Modules.cohomologyδBaseLinear k V hS (n + 1) (n + 2) rfl
      have hex_δf : Function.Exact δ0 f1 := by
        simpa only [δ0, f1, Scheme.Modules.coe_cohomologyδBaseLinear,
          Scheme.Modules.coe_cohomologyMapBaseLinear] using
          Scheme.Modules.exact_cohomologyδ_cohomologyMap hS n (n + 1) rfl
      have hex_fg : Function.Exact f1 g1 := by
        simpa only [f1, g1, Scheme.Modules.coe_cohomologyMapBaseLinear] using
          Scheme.Modules.exact_cohomologyMap_cohomologyMap hS (n + 1)
      have hex_gδ : Function.Exact g1 δ1 :=
        Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k V hS (n + 1)
      have hdimB : finrank k (Scheme.Modules.Cohomology S.X₁ (n + 1)) =
          finrank k (LinearMap.range f1) + finrank k (LinearMap.range δ0) := by
        rw [← LinearMap.finrank_range_add_finrank_ker f1, hex_δf.linearMap_ker_eq]
      have hdimZ : finrank k (Scheme.Modules.Cohomology S.X₂ (n + 1)) =
          finrank k (LinearMap.range g1) + finrank k (LinearMap.range f1) := by
        rw [← LinearMap.finrank_range_add_finrank_ker g1, hex_fg.linearMap_ker_eq]
      have hdimH : finrank k (Scheme.Modules.Cohomology S.X₃ (n + 1)) =
          finrank k (LinearMap.range δ1) + finrank k (LinearMap.range g1) := by
        rw [← LinearMap.finrank_range_add_finrank_ker δ1, hex_gδ.linearMap_ker_eq]
      rw [Scheme.Modules.eulerCharBelow_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        hdimB, hdimZ, hdimH]
      push_cast
      linear_combination ih'
  have hfinal := htel d le_rfl
  have hδd : Scheme.Modules.cohomologyδBaseLinear k V hS d (d + 1) rfl = 0 :=
    LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  rw [hδd, LinearMap.range_zero, finrank_bot, Nat.cast_zero, mul_zero] at hfinal
  linarith

/-- **Consequence 3 (Leray Euler characteristic formula and finite-dimensionality)**: over a field
`k`, if `g : W ⟶ V` is a `k`-morphism between Noetherian schemes of Krull dimension `≤ d` and
`H^p(V, R^q g_* M)` is finite-dimensional for all `p, q ≤ d`, then `H^q(W, M)` is
finite-dimensional for all `q` and
`χ_{≤ d}(W, M) = ∑_{q=0}^d (-1)^q χ_{≤ d}(V, R^q g_* M)`. -/
theorem eulerCharBelow_eq_sum_higherDirectImage_and_finiteDimensional (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [NoetherianSpace W] [NoetherianSpace V]
    {d : ℕ} (hW : topologicalKrullDim W ≤ d) (hV : topologicalKrullDim V ≤ d) (M : W.Modules)
    (hfin : ∀ q ≤ d, ∀ p ≤ d,
      FiniteDimensional k (Scheme.Modules.Cohomology ((g.higherDirectImage q).obj M) p)) :
    (∀ q, FiniteDimensional k (Scheme.Modules.Cohomology M q)) ∧
    Scheme.Modules.eulerCharBelow k W M (d + 1) =
      ∑ q ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ q *
          Scheme.Modules.eulerCharBelow k V ((g.higherDirectImage q).obj M) (d + 1) := by
  obtain ⟨Z, B, H, K, S₁, S₂, hS₁, hS₂, hB0, hHiso, hE0, hEsucc⟩ :=
    exists_flasque_leray_decomposition k g M
  -- Every `H q` vanishes for `q > d`, and `H^p(V, H q)` is finite-dimensional for ALL `p, q`.
  have hH_zero : ∀ q, d < q → IsZero (H q) := fun q hq ↦
    IsZero.of_iso (isZero_higherDirectImage_of_topologicalKrullDim_le g hW M hq) (hHiso q).some
  have hH_fd : ∀ q p, FiniteDimensional k (Scheme.Modules.Cohomology (H q) p) := by
    intro q p
    by_cases hq : q ≤ d
    · by_cases hp : p ≤ d
      · have _ := hfin q hq p hp
        exact Module.Finite.equiv
          (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (hHiso q).some p).symm
      · push Not at hp
        have _ : Subsingleton (Scheme.Modules.Cohomology (H q) p) :=
          subsingleton_cohomology_of_topologicalKrullDim_le hV (H q) hp
        infer_instance
    · push Not at hq
      have _ : Subsingleton (Scheme.Modules.Cohomology (H q) p) :=
        subsingleton_cohomology_of_isZero (hH_zero q hq) p
      infer_instance
  -- Descending induction on `p = d + 1 - r` (`r ≤ d`, so `p ≥ 1`): `H^p(V, Z q)` and `H^p(V, B q)`
  -- are finite-dimensional.
  have hBZ_fd : ∀ r ≤ d, ∀ q,
      FiniteDimensional k (Scheme.Modules.Cohomology (Z q) (d + 1 - r)) ∧
      FiniteDimensional k (Scheme.Modules.Cohomology (B q) (d + 1 - r)) := by
    intro r
    induction r with
    | zero =>
      intro _ q
      simp only [Nat.sub_zero]
      have _ := subsingleton_cohomology_of_topologicalKrullDim_le hV (Z q) (Nat.lt_succ_self d)
      have _ := subsingleton_cohomology_of_topologicalKrullDim_le hV (B q) (Nat.lt_succ_self d)
      exact ⟨inferInstance, inferInstance⟩
    | succ r ih =>
      intro hr q
      have hpos : ∃ p, d + 1 - (r + 1) = p + 1 := ⟨d - (r + 1), by omega⟩
      obtain ⟨p, hp⟩ := hpos
      have hp2 : d + 1 - r = p + 2 := by omega
      have hB_fd : FiniteDimensional k (Scheme.Modules.Cohomology (B q) (p + 1)) := by
        cases q with
        | zero =>
          have _ : Subsingleton (Scheme.Modules.Cohomology (B 0) (p + 1)) :=
            subsingleton_cohomology_of_isZero hB0 (p + 1)
          infer_instance
        | succ q =>
          have ⟨h1X1, h1X2, h1X3, h1Ex, h1Fl⟩ := hS₁ q
          have _ : (S₁ q).X₂.presheaf.IsFlasque := h1X2.symm ▸ h1Fl
          have e := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
            k h1Ex p
          have _ : FiniteDimensional k (Scheme.Modules.Cohomology (S₁ q).X₁ (p + 2)) :=
            h1X1.symm ▸ (hp2 ▸ (ih (Nat.le_of_succ_le hr) q).1)
          have hfd := Module.Finite.equiv e.symm
          exact h1X3 ▸ hfd
      have hZ_fd : FiniteDimensional k (Scheme.Modules.Cohomology (Z q) (p + 1)) := by
        have ⟨h2X1, h2X2, h2X3, h2Ex⟩ := hS₂ q
        have _ : FiniteDimensional k (Scheme.Modules.Cohomology (S₂ q).X₁ (p + 1)) :=
          h2X1.symm ▸ hB_fd
        have _ : FiniteDimensional k (Scheme.Modules.Cohomology (S₂ q).X₃ (p + 1)) :=
          h2X3.symm ▸ hH_fd q (p + 1)
        exact h2X2 ▸ Scheme.Modules.finiteDimensional_cohomology_X₂ k V h2Ex (p + 1)
      rw [hp]
      exact ⟨hZ_fd, hB_fd⟩
  have hZ_pos_fd : ∀ q p, 1 ≤ p → p ≤ d →
      FiniteDimensional k (Scheme.Modules.Cohomology (Z q) p) := by
    intro q p hp1 hpd
    have h := (hBZ_fd (d + 1 - p) (by omega) q).1
    have heq : d + 1 - (d + 1 - p) = p := by omega
    exact heq ▸ h
  have hB_pos_fd : ∀ q p, 1 ≤ p → p ≤ d →
      FiniteDimensional k (Scheme.Modules.Cohomology (B q) p) := by
    intro q p hp1 hpd
    have h := (hBZ_fd (d + 1 - p) (by omega) q).2
    have heq : d + 1 - (d + 1 - p) = p := by omega
    exact heq ▸ h
  -- Define `Q q`, `α q`, `β q`.
  let Q : ℕ → Type u := fun q ↦
    Scheme.Modules.Cohomology (S₂ q).X₂ 0 ⧸
      LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ q).f 0)
  let α : ℕ → ℤ := fun q ↦
    ∑ p ∈ Finset.range d, (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology (Z q) (p + 1)) : ℤ)
  let β : ℕ → ℤ := fun q ↦
    ∑ p ∈ Finset.range d, (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology (B q) (p + 1)) : ℤ)
  -- `Q q` injects into `H^0(V, H q)`, hence is finite-dimensional!
  have hQ_fd : ∀ q, FiniteDimensional k (Q q) := by
    intro q
    have ⟨_, _, h2X3, h2Ex⟩ := hS₂ q
    let g0 := Scheme.Modules.cohomologyMapBaseLinear k V (S₂ q).g 0
    have hex0 : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ q).f 0) g0 := by
      rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
      exact Scheme.Modules.exact_cohomologyMap_cohomologyMap h2Ex 0
    have hker : LinearMap.ker g0 =
        LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ q).f 0) :=
      hex0.linearMap_ker_eq
    let eQ : Q q ≃ₗ[k] LinearMap.range g0 :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans g0.quotKerEquivRange
    have _ : FiniteDimensional k (Scheme.Modules.Cohomology (S₂ q).X₃ 0) := h2X3.symm ▸ hH_fd q 0
    have _ : FiniteDimensional k (LinearMap.range g0) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.equiv eQ.symm
  -- Finite-dimensionality of `H^q(W, M)` for ALL `q`.
  have hM_fd : ∀ q, FiniteDimensional k (Scheme.Modules.Cohomology M q) := by
    intro q
    cases q with
    | zero =>
      have ⟨h2X1, h2X2, h2X3, h2Ex⟩ := hS₂ 0
      have hB0_0 : Subsingleton (Scheme.Modules.Cohomology (B 0) 0) :=
        subsingleton_cohomology_of_isZero hB0 0
      have _ : Subsingleton (Scheme.Modules.Cohomology (S₂ 0).X₁ 0) := h2X1.symm ▸ hB0_0
      have hex0 : Function.Exact
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ 0).f 0)
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ 0).g 0) := by
        rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
        exact Scheme.Modules.exact_cohomologyMap_cohomologyMap h2Ex 0
      have hZ0_inj : Function.Injective
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ 0).g 0) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        obtain ⟨y, hy⟩ := (hex0 x).mp hx
        rw [← hy, Subsingleton.elim y 0, map_zero]
        exact Submodule.zero_mem _
      have _ : FiniteDimensional k (Scheme.Modules.Cohomology (S₂ 0).X₃ 0) := h2X3.symm ▸ hH_fd 0 0
      have _ : FiniteDimensional k (LinearMap.range
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ 0).g 0)) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      have hZ0_fd : FiniteDimensional k (Scheme.Modules.Cohomology (Z 0) 0) :=
        h2X2 ▸ Module.Finite.equiv (LinearEquiv.ofInjective _ hZ0_inj).symm
      have _ := hZ0_fd
      exact Module.Finite.equiv hE0.some.symm
    | succ q =>
      obtain ⟨ι, π, _, hex, hπ_surj⟩ := hEsucc q
      have _ : FiniteDimensional k (Scheme.Modules.Cohomology (Z q) 1) := by
        by_cases hd0 : d = 0
        · subst hd0
          have _ := subsingleton_cohomology_of_topologicalKrullDim_le hV (Z q) Nat.one_pos
          infer_instance
        · exact hZ_pos_fd q 1 le_rfl (Nat.pos_of_ne_zero hd0)
      have _ := hQ_fd (q + 1)
      exact Module.Finite.of_exact hex hπ_surj
  -- Identity 1: `dim H^1(V, Z q) = α q + β (q + 1)` for all `q`.
  have hId1 : ∀ q, (finrank k (Scheme.Modules.Cohomology (Z q) 1) : ℤ) = α q + β (q + 1) := by
    intro q
    cases d with
    | zero =>
      have _ := subsingleton_cohomology_of_topologicalKrullDim_le hV (Z q) Nat.one_pos
      rw [Module.finrank_zero_of_subsingleton]
      simp [α, β]
    | succ d' =>
      have ⟨h1X1, h1X2, h1X3, h1Ex, h1Fl⟩ := hS₁ q
      have _ : (S₁ q).X₂.presheaf.IsFlasque := h1X2.symm ▸ h1Fl
      have hB_eq : ∀ p, finrank k (Scheme.Modules.Cohomology (B (q + 1)) (p + 1)) =
          finrank k (Scheme.Modules.Cohomology (Z q) (p + 2)) := fun p ↦ by
        have e := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
          k h1Ex p
        have h := e.finrank_eq
        rw [h1X3, h1X1] at h
        exact h
      have hvan_top : finrank k (Scheme.Modules.Cohomology (Z q) (d' + 2)) = 0 := by
        have _ := subsingleton_cohomology_of_topologicalKrullDim_le hV (Z q)
          (show d' + 1 < d' + 2 by omega)
        exact Module.finrank_zero_of_subsingleton
      dsimp only [α, β]
      simp_rw [hB_eq]
      rw [Finset.sum_range_succ' (f := fun p ↦
        (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology (Z q) (p + 1)) : ℤ)) d']
      rw [Finset.sum_range_succ (f := fun p ↦
        (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology (Z q) (p + 2)) : ℤ)) d']
      rw [hvan_top, Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul]
      have hneg : ∑ p ∈ Finset.range d',
          (-1 : ℤ) ^ (p + 1) * (finrank k (Scheme.Modules.Cohomology (Z q) (p + 1 + 1)) : ℤ) =
          -(∑ p ∈ Finset.range d',
            (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology (Z q) (p + 2)) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [pow_succ]
        ring
      rw [hneg]
      ring
  -- Identity 2: `dim Q q = χ(V, H q) + α q - β q` for all `q`.
  have hId2 : ∀ q, (finrank k (Q q) : ℤ) =
      Scheme.Modules.eulerCharBelow k V (H q) (d + 1) + α q - β q := by
    intro q
    have ⟨h2X1, h2X2, h2X3, h2Ex⟩ := hS₂ q
    have hres := finrank_quot_zero_eq_eulerChar_add_sub h2Ex d
      (fun p hp1 hpd ↦ h2X1.symm ▸ hB_pos_fd q p hp1 hpd)
      (fun p hp1 hpd ↦ h2X2.symm ▸ hZ_pos_fd q p hp1 hpd)
      (fun p _ ↦ h2X3.symm ▸ hH_fd q p)
      (subsingleton_cohomology_of_topologicalKrullDim_le hV _ (Nat.lt_succ_self d))
    have hα : α q = ∑ p ∈ Finset.range d,
        (-1 : ℤ) ^ p * (finrank k (Scheme.Modules.Cohomology (S₂ q).X₂ (p + 1)) : ℤ) := by
      dsimp only [α]
      rw [← h2X2]
    dsimp only [Q, β]
    rw [hα, ← h2X1, ← h2X3]
    exact hres
  -- Identity 3: `dim H^0(W, M) = χ(V, H 0) + α 0`,
  -- `dim H^{q+1}(W, M) = χ(V, H(q+1)) + α(q+1) + α q`.
  have hE_zero : (finrank k (Scheme.Modules.Cohomology M 0) : ℤ) =
      Scheme.Modules.eulerCharBelow k V (H 0) (d + 1) + α 0 := by
    have hβ0 : β 0 = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have _ : Subsingleton (Scheme.Modules.Cohomology (B 0) (p + 1)) :=
        subsingleton_cohomology_of_isZero hB0 (p + 1)
      simp [Module.finrank_zero_of_subsingleton]
    have hrange0 : LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ 0).f 0) = ⊥ := by
      have ⟨h2X1, _, _, _⟩ := hS₂ 0
      have _ : Subsingleton (Scheme.Modules.Cohomology (S₂ 0).X₁ 0) :=
        h2X1.symm ▸ subsingleton_cohomology_of_isZero hB0 0
      rw [eq_bot_iff]
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
      exact Submodule.zero_mem _
    have ⟨_, h2X2, _, _⟩ := hS₂ 0
    have eZ0Q : Scheme.Modules.Cohomology (Z 0) 0 ≃ₗ[k] Q 0 :=
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso h2X2.symm) 0).trans
        (Submodule.quotEquivOfEqBot _ hrange0).symm
    have hdim := (hE0.some.trans eZ0Q).finrank_eq
    rw [hdim, hId2 0, hβ0, sub_zero]
  have hE_succ : ∀ q, (finrank k (Scheme.Modules.Cohomology M (q + 1)) : ℤ) =
      Scheme.Modules.eulerCharBelow k V (H (q + 1)) (d + 1) + α (q + 1) + α q := by
    intro q
    obtain ⟨ι, π, hι_inj, hex, hπ_surj⟩ := hEsucc q
    have _ := hM_fd (q + 1)
    have hker : LinearMap.ker π = LinearMap.range ι := hex.linearMap_ker_eq
    have hrank : finrank k (Scheme.Modules.Cohomology M (q + 1)) =
        finrank k (Q (q + 1)) + finrank k (Scheme.Modules.Cohomology (Z q) 1) := by
      rw [← LinearMap.finrank_range_add_finrank_ker π, hker,
        LinearMap.finrank_range_of_inj hι_inj,
        (LinearMap.range_eq_top.mpr hπ_surj), finrank_top]
    rw [hrank, Nat.cast_add, hId2 (q + 1), hId1 q]
    ring
  -- Telescope `∑_{q=0}^{n} (-1)^q dim H^q(W, M) = ∑_{q=0}^{n} (-1)^q χ(V, H q) + (-1)^n α n`.
  have htelescope : ∀ n,
      (∑ q ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ q * (finrank k (Scheme.Modules.Cohomology M q) : ℤ)) =
      (∑ q ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ q * Scheme.Modules.eulerCharBelow k V (H q) (d + 1)) +
      (-1 : ℤ) ^ n * α n := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, one_mul, one_mul, one_mul, hE_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ (f := fun q ↦
          (-1 : ℤ) ^ q * (finrank k (Scheme.Modules.Cohomology M q) : ℤ)),
        Finset.sum_range_succ (f := fun q ↦
          (-1 : ℤ) ^ q * Scheme.Modules.eulerCharBelow k V (H q) (d + 1)),
        ih, hE_succ n, pow_succ]
      ring
  -- Vanishing of `α (2 * d)`: for `q > d`, `H q = 0 ⇒ H^p(V, Z q) ≃ H^{p+1}(V, Z (q-1))`.
  have hZ_shift_vanish : ∀ r p, 1 ≤ p →
      Nonempty (Scheme.Modules.Cohomology (Z (d + r)) p ≃ₗ[k]
        Scheme.Modules.Cohomology (Z d) (p + r)) := by
    intro r
    induction r with
    | zero =>
      intro p _
      exact ⟨LinearEquiv.refl k _⟩
    | succ r ih =>
      intro p hp
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have ⟨h2X1, h2X2, h2X3, h2Ex⟩ := hS₂ (d + r + 1)
      have hH_isZ : IsZero (H (d + r + 1)) := hH_zero (d + r + 1) (by omega)
      have _ : Subsingleton (Scheme.Modules.Cohomology (S₂ (d + r + 1)).X₃ p') :=
        h2X3.symm ▸ subsingleton_cohomology_of_isZero hH_isZ p'
      have _ : Subsingleton (Scheme.Modules.Cohomology (S₂ (d + r + 1)).X₃ (p' + 1)) :=
        h2X3.symm ▸ subsingleton_cohomology_of_isZero hH_isZ (p' + 1)
      have hex_δf : Function.Exact
          (Scheme.Modules.cohomologyδBaseLinear k V h2Ex p' (p' + 1) rfl)
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ (d + r + 1)).f (p' + 1)) := by
        rw [Scheme.Modules.coe_cohomologyδBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
        exact Scheme.Modules.exact_cohomologyδ_cohomologyMap h2Ex p' (p' + 1) rfl
      have hex_fg : Function.Exact
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ (d + r + 1)).f (p' + 1))
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ (d + r + 1)).g (p' + 1)) := by
        rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
        exact Scheme.Modules.exact_cohomologyMap_cohomologyMap h2Ex (p' + 1)
      have hbij : Function.Bijective
          (Scheme.Modules.cohomologyMapBaseLinear k V (S₂ (d + r + 1)).f (p' + 1)) := by
        refine ⟨?_, ?_⟩
        · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro x hx
          obtain ⟨y, hy⟩ := (hex_δf x).mp hx
          rw [← hy, Subsingleton.elim y 0, map_zero]
          exact Submodule.zero_mem _
        · intro y
          exact (hex_fg y).mp (Subsingleton.elim _ _)
      let eBZ : Scheme.Modules.Cohomology (Z (d + r + 1)) (p' + 1) ≃ₗ[k]
          Scheme.Modules.Cohomology (B (d + r + 1)) (p' + 1) :=
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso h2X2.symm) _).trans <|
          (LinearEquiv.ofBijective _ hbij).symm.trans
            (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso h2X1) _)
      have ⟨h1X1, h1X2, h1X3, h1Ex, h1Fl⟩ := hS₁ (d + r)
      have _ : (S₁ (d + r)).X₂.presheaf.IsFlasque := h1X2.symm ▸ h1Fl
      let eB_Z : Scheme.Modules.Cohomology (B (d + r + 1)) (p' + 1) ≃ₗ[k]
          Scheme.Modules.Cohomology (Z (d + r)) (p' + 2) :=
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso h1X3.symm) _).trans <|
          (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
            k h1Ex p').trans
            (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso h1X1) _)
      obtain ⟨e_ih⟩ := ih (p' + 2) (by omega)
      have hidx : p' + 2 + r = p' + 1 + (r + 1) := by omega
      rw [← hidx]
      exact ⟨eBZ.trans (eB_Z.trans e_ih)⟩
  have hα2d : α (d + d) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    obtain ⟨e⟩ := hZ_shift_vanish d (p + 1) (Nat.succ_pos p)
    have _ := subsingleton_cohomology_of_topologicalKrullDim_le hV (Z d)
      (show d < p + 1 + d by omega)
    have _ : Subsingleton (Scheme.Modules.Cohomology (Z (d + d)) (p + 1)) :=
      e.subsingleton_congr.mpr inferInstance
    simp [Module.finrank_zero_of_subsingleton]
  -- Now truncate both sides of `htelescope (d + d)` back to `range (d + 1)`.
  have htel2d := htelescope (d + d)
  rw [hα2d, mul_zero, add_zero] at htel2d
  have hLHS : (∑ q ∈ Finset.range (d + d + 1),
      (-1 : ℤ) ^ q * (finrank k (Scheme.Modules.Cohomology M q) : ℤ)) =
      Scheme.Modules.eulerCharBelow k W M (d + 1) := by
    rw [eulerCharBelow_eq_sum]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hqnot ↦ ?_).symm
    simp only [Finset.mem_range] at hq hqnot
    have _ := subsingleton_cohomology_of_topologicalKrullDim_le hW M (by omega : d < q)
    simp [Module.finrank_zero_of_subsingleton]
  have hRHS : (∑ q ∈ Finset.range (d + d + 1),
      (-1 : ℤ) ^ q * Scheme.Modules.eulerCharBelow k V (H q) (d + 1)) =
      ∑ q ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ q *
          Scheme.Modules.eulerCharBelow k V ((g.higherDirectImage q).obj M) (d + 1) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ d + d + 1))]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Scheme.Modules.eulerCharBelow_congr k (hHiso q).some (d + 1)]
    · intro q hq hqnot
      simp only [Finset.mem_range] at hq hqnot
      have h0 : Scheme.Modules.eulerCharBelow k V (H q) (d + 1) = 0 := by
        rw [eulerCharBelow_eq_sum]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have _ : Subsingleton (Scheme.Modules.Cohomology (H q) p) :=
          subsingleton_cohomology_of_isZero (hH_zero q (by omega)) p
        simp [Module.finrank_zero_of_subsingleton]
      rw [h0, mul_zero]
  exact ⟨hM_fd, hLHS.symm.trans (htel2d.trans hRHS)⟩

/-- Finite-dimensionality half of
`eulerCharBelow_eq_sum_higherDirectImage_and_finiteDimensional`. -/
theorem finiteDimensional_cohomology_of_higherDirectImage (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [NoetherianSpace W] [NoetherianSpace V]
    {d : ℕ} (hW : topologicalKrullDim W ≤ d) (hV : topologicalKrullDim V ≤ d) (M : W.Modules)
    (hfin : ∀ q ≤ d, ∀ p ≤ d,
      FiniteDimensional k (Scheme.Modules.Cohomology ((g.higherDirectImage q).obj M) p)) :
    ∀ q, FiniteDimensional k (Scheme.Modules.Cohomology M q) :=
  (eulerCharBelow_eq_sum_higherDirectImage_and_finiteDimensional k g hW hV M hfin).1

/-- Leray Euler characteristic formula half of
`eulerCharBelow_eq_sum_higherDirectImage_and_finiteDimensional`. -/
theorem eulerCharBelow_eq_sum_higherDirectImage (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [NoetherianSpace W] [NoetherianSpace V]
    {d : ℕ} (hW : topologicalKrullDim W ≤ d) (hV : topologicalKrullDim V ≤ d) (M : W.Modules)
    (hfin : ∀ q ≤ d, ∀ p ≤ d,
      FiniteDimensional k (Scheme.Modules.Cohomology ((g.higherDirectImage q).obj M) p)) :
    Scheme.Modules.eulerCharBelow k W M (d + 1) =
      ∑ q ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ q * Scheme.Modules.eulerCharBelow k V ((g.higherDirectImage q).obj M) (d + 1) :=
  (eulerCharBelow_eq_sum_higherDirectImage_and_finiteDimensional k g hW hV M hfin).2

end Consequences

end AlgebraicGeometry
