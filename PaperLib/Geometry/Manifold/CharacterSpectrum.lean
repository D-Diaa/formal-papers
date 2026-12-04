module

public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Character Spectrum, Maximal Ideals, and Smooth Map Reconstruction

Algebraic spectrum of `C^n` and `C^∞` real-valued function algebras on charted spaces and smooth
manifolds, Milnor's character theorem, contravariant reconstruction of smooth maps and
diffeomorphisms from `ℝ`-algebra homomorphisms, and free maximal ideals on noncompact manifolds,
built on `TauCeti.Geometry.Manifold.Algebra.SmoothFunctions` and
`TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic`:

1. **Compactly supported smooth ideal**: `ContMDiffMap.compactSupportIdeal`, with
   `compactSupportIdeal I M = ⊤ ↔ CompactSpace M` (`ContMDiffMap.compactSupportIdeal_eq_top_iff`).
2. **Vanishing ideals and compact containment**: surjectivity of point evaluations,
   `TauCeti.quotientSmoothVanishingIdealAlgEquiv`, `TauCeti.instIsMaximalSmoothVanishingIdeal`,
   proper ideal containment on compact spaces (`ContMDiffMap.exists_le_ker_evalRingHom_of_ne_top`),
   bump separation, and `TauCeti.smoothMaximalIdealEquiv`.
3. **Milnor's exercise and smooth map reconstruction**: character bijections
   `ContMDiffMap.evalAlgHomEquiv` and `ContMDiffMap.modelEvalAlgHomEquiv`, smooth map pullbacks
   `ContMDiffMap.compRightAlgHomEquiv` and `ContMDiffMap.modelCompRightAlgHomEquiv`, and
   diffeomorphism classifications `Diffeomorph.compRightAlgEquivEquiv` and
   `Diffeomorph.modelCompRightAlgEquivEquiv`.
4. **Noncompact free maximal ideals**: free maximal ideals containing `compactSupportIdeal I M`
   (`TauCeti.exists_isMaximal_compactSupportIdeal_le_and_ne_smoothVanishingIdeal`) and non-real
   quotient fields on nontrivial finite-dimensional normed spaces
   (`TauCeti.exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom`).

## Main declarations

* `ContMDiffMap.compactSupportIdeal`, `ContMDiffMap.compactSupportIdeal_eq_top_iff`.
* `ContMDiffMap.evalRingHom_surjective`, `ContMDiffMap.evalAlgHom_apply_surjective`,
  `TauCeti.quotientSmoothVanishingIdealAlgEquiv`, `TauCeti.instIsMaximalSmoothVanishingIdeal`,
  `ContMDiffMap.exists_le_ker_evalRingHom_of_ne_top`, `TauCeti.smoothMaximalIdealEquiv`.
* `ContMDiffMap.evalAlgHomEquiv`, `ContMDiffMap.modelEvalAlgHomEquiv`,
  `ContMDiffMap.compRightAlgHomEquiv`, `ContMDiffMap.modelCompRightAlgHomEquiv`,
  `Diffeomorph.compRightAlgEquivEquiv`, `Diffeomorph.modelCompRightAlgEquivEquiv`.
* `TauCeti.exists_isMaximal_compactSupportIdeal_le_and_ne_smoothVanishingIdeal`,
  `TauCeti.exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom`,
  `TauCeti.exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom_real`.
-/

public section

open scoped ContDiff Manifold Topology

/-! ### 1. Compactly supported smooth ideal -/

namespace ContMDiffMap

section CompactSupportIdeal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The ideal of smooth real-valued functions on `M` with compact topological support. -/
def compactSupportIdeal : Ideal C^∞⟮I, M; ℝ⟯ where
  carrier := {f : C^∞⟮I, M; ℝ⟯ | HasCompactSupport (f : M → ℝ)}
  add_mem' {f g} hf hg := by rw [Set.mem_ofPred_eq, ContMDiffMap.coe_add]; exact hf.add hg
  zero_mem' := by rw [Set.mem_ofPred_eq, ContMDiffMap.coe_zero]; exact HasCompactSupport.zero
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, ContMDiffMap.coe_mul]
    exact hf.mul_left

/-- The underlying set of `ContMDiffMap.compactSupportIdeal I M` consists of all smooth functions
with compact topological support. -/
theorem compactSupportIdeal_def :
    (compactSupportIdeal I M : Set C^∞⟮I, M; ℝ⟯) =
      {f : C^∞⟮I, M; ℝ⟯ | HasCompactSupport (f : M → ℝ)} := (rfl)

variable {I M}

/-- Membership in `ContMDiffMap.compactSupportIdeal I M` holds if and only if `f` has compact
topological support. -/
@[simp, grind =]
theorem mem_compactSupportIdeal_iff {f : C^∞⟮I, M; ℝ⟯} :
    f ∈ compactSupportIdeal I M ↔ HasCompactSupport (f : M → ℝ) := Iff.rfl

/-- The compactly supported smooth ideal on `M` equals `⊤` if and only if `M` is compact. -/
@[simp] theorem compactSupportIdeal_eq_top_iff : compactSupportIdeal I M = ⊤ ↔ CompactSpace M := by
  rw [Ideal.eq_top_iff_one, mem_compactSupportIdeal_iff, ContMDiffMap.coe_one]
  refine ⟨fun h ↦ ⟨?_⟩, fun _ ↦ .of_compactSpace _⟩
  have hsupp : Function.support (1 : M → ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ one_ne_zero
  have htsupp : tsupport (1 : M → ℝ) = Set.univ := by rw [tsupport, hsupp, closure_univ]
  rwa [HasCompactSupport, htsupp] at h

/-- The compactly supported smooth ideal on `M` is proper if and only if `M` is noncompact. -/
theorem compactSupportIdeal_ne_top_iff : compactSupportIdeal I M ≠ ⊤ ↔ NoncompactSpace M := by
  rw [Ne, compactSupportIdeal_eq_top_iff, ← not_compactSpace_iff]

end CompactSupportIdeal

/-! ### 2. Point evaluations, vanishing ideals, compact containment, and point separation -/

section EvalSurjective

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}

/-- Point evaluation `ContMDiffMap.evalRingHom x` sends `f` to `f x`. -/
@[simp] theorem evalRingHom_apply {R : Type*} [CommRing R] [TopologicalSpace R] [ChartedSpace H' R]
    [ContMDiffRing I' n R] (x : M) (f : C^n⟮I, M; I', R⟯) : evalRingHom x f = f x := (rfl)

/-- Evaluation of `C^n` functions at `x : M` is surjective onto the target commutative `C^n` ring
`R`, as witnessed by constant `C^n` maps. -/
theorem evalRingHom_surjective {R : Type*} [CommRing R] [TopologicalSpace R] [ChartedSpace H' R]
    [ContMDiffRing I' n R] (x : M) :
    Function.Surjective (evalRingHom x : C^n⟮I, M; I', R⟯ →+* R) :=
  fun r ↦ ⟨ContMDiffMap.const r, rfl⟩

/-- Evaluation of `C^n` algebra-valued functions at `x : M` is surjective onto the target normed
`𝕜`-algebra `A`, as witnessed by constant `C^n` maps. -/
theorem evalAlgHom_apply_surjective {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [ContMDiffRing 𝓘(𝕜, A) n A] (x : M) :
    Function.Surjective (evalAlgHom x : C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] A) :=
  fun a ↦ ⟨ContMDiffMap.const a, evalAlgHom_apply A x (ContMDiffMap.const a)⟩

end EvalSurjective

section CompactContainment

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The kernel of `ContMDiffMap.evalRingHom x` on smooth real-valued functions is
`TauCeti.smoothVanishingIdeal I x`. -/
theorem ker_evalRingHom_eq_smoothVanishingIdeal (x : M) :
    RingHom.ker (evalRingHom x : C^∞⟮I, M; ℝ⟯ →+* ℝ) = TauCeti.smoothVanishingIdeal I x :=
  Ideal.ext fun f ↦ by rw [RingHom.mem_ker, evalRingHom_apply, TauCeti.mem_smoothVanishingIdeal_iff]

/-- The kernel of `ContMDiffMap.evalAlgHom x` on smooth real-valued functions is
`TauCeti.smoothVanishingIdeal I x`. -/
@[simp] theorem ker_evalAlgHom_eq_smoothVanishingIdeal (x : M) :
    RingHom.ker (evalAlgHom x : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ) = TauCeti.smoothVanishingIdeal I x :=
  Ideal.ext fun f ↦ by rw [RingHom.mem_ker, evalAlgHom_apply, TauCeti.mem_smoothVanishingIdeal_iff]

/-- On a compact charted space `M`, every proper ideal of `C^n⟮I, M; ℝ⟯` is contained in the kernel
of evaluation at some point of `M`. -/
theorem exists_le_ker_evalRingHom_of_ne_top [CompactSpace M] {n : ℕ∞ω}
    {J : Ideal C^n⟮I, M; ℝ⟯} (hJ : J ≠ ⊤) : ∃ x : M, J ≤ RingHom.ker (evalRingHom x) := by
  by_contra! h
  choose f hfJ hfx using fun x ↦ Set.not_subset.mp (h x)
  let U (x : M) : Set M := {y : M | 0 < (f x y) ^ 2}
  have hU_open (x : M) : IsOpen (U x) :=
    isOpen_lt continuous_const (((f x).contMDiff.continuous).pow 2)
  have hU_cov : (Set.univ : Set M) ⊆ ⋃ x : M, U x := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, sq_pos_of_ne_zero (hfx y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let G : C^n⟮I, M; ℝ⟯ := ∑ x ∈ s, f x ^ 2
  have hGJ : G ∈ J := Ideal.sum_mem J fun x _ ↦ sq (f x) ▸ Ideal.mul_mem_left J (f x) (hfJ x)
  have hG_ne (y : M) : G y ≠ 0 := by
    obtain ⟨x₀, hx₀, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    have hGy : G y = ∑ x ∈ s, (f x y) ^ 2 := by simp [G]
    exact (lt_of_lt_of_le hy (hGy ▸ Finset.single_le_sum (fun x _ ↦ sq_nonneg (f x y)) hx₀)).ne'
  let H : C^n⟮I, M; ℝ⟯ := ⟨fun y ↦ (G y)⁻¹, G.contMDiff.inv₀ hG_ne⟩
  have hHG : H * G = 1 := ContMDiffMap.ext fun y ↦ inv_mul_cancel₀ (hG_ne y)
  apply hJ
  rw [Ideal.eq_top_iff_one, ← hHG]
  exact Ideal.mul_mem_left J H hGJ

end CompactContainment

section BumpSeparation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Every neighborhood `U` of `x` in a finite-dimensional Hausdorff smooth manifold contains the
topological support of a compactly supported smooth function taking the value `1` at `x`. -/
theorem exists_mem_compactSupportIdeal_eq_one_of_mem_nhds {x : M} {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ f ∈ compactSupportIdeal I M, tsupport (f : M → ℝ) ⊆ U ∧ f x = 1 := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hU
  exact ⟨⟨b, b.contMDiff⟩, b.hasCompactSupport, hb, b.eq_one⟩

/-- Compactly supported smooth bump functions separate distinct points of a finite-dimensional
Hausdorff smooth manifold. -/
theorem exists_mem_compactSupportIdeal_apply_eq_one_apply_eq_zero {x y : M} (hxy : x ≠ y) :
    ∃ f ∈ compactSupportIdeal I M, f x = 1 ∧ f y = 0 := by
  obtain ⟨f, hf, hsupp, hfx⟩ :=
    exists_mem_compactSupportIdeal_eq_one_of_mem_nhds I (isOpen_compl_singleton.mem_nhds hxy)
  exact ⟨f, hf, hfx, by_contra fun hy ↦ hsupp (subset_tsupport (f : M → ℝ) hy) rfl⟩

variable {I} in
/-- Point evaluation `x ↦ ContMDiffMap.evalAlgHom x` is injective on a finite-dimensional Hausdorff
smooth manifold. -/
theorem evalAlgHom_injective :
    Function.Injective (evalAlgHom (I := I) (M := M) (n := ∞) (A := ℝ)) := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, -, hfx, hfy⟩ := exists_mem_compactSupportIdeal_apply_eq_one_apply_eq_zero I hne
  have heq := DFunLike.congr_fun hxy f
  rw [evalAlgHom_apply, evalAlgHom_apply, hfx, hfy] at heq
  exact one_ne_zero heq

end BumpSeparation

end ContMDiffMap

namespace TauCeti

section VanishingIdealMaximal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluation at `x : M` induces an `ℝ`-algebra isomorphism from the quotient of `C^∞⟮I, M; ℝ⟯` by
`TauCeti.smoothVanishingIdeal I x` onto `ℝ`, with inverse sending a scalar to its constant smooth
function class. -/
noncomputable def quotientSmoothVanishingIdealAlgEquiv (x : M) :
    (C^∞⟮I, M; ℝ⟯ ⧸ smoothVanishingIdeal I x) ≃ₐ[ℝ] ℝ :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (smoothVanishingIdeal I x) (ContMDiffMap.evalAlgHom x)
      fun _ hf ↦ (ContMDiffMap.evalAlgHom_apply ℝ x _).trans (mem_smoothVanishingIdeal_iff.mp hf))
    (Algebra.ofId ℝ (C^∞⟮I, M; ℝ⟯ ⧸ smoothVanishingIdeal I x))
    (AlgHom.ext fun c ↦ by simp)
    (AlgHom.ext fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
      change Ideal.Quotient.mk (smoothVanishingIdeal I x)
          (algebraMap ℝ C^∞⟮I, M; ℝ⟯ (ContMDiffMap.evalAlgHom x f)) =
        Ideal.Quotient.mk (smoothVanishingIdeal I x) f
      rw [Ideal.Quotient.eq, mem_smoothVanishingIdeal_iff]
      simp)

variable {I}

/-- `TauCeti.quotientSmoothVanishingIdealAlgEquiv` evaluates a coset representative at `x`. -/
@[simp] theorem quotientSmoothVanishingIdealAlgEquiv_apply (x : M) (f : C^∞⟮I, M; ℝ⟯) :
    quotientSmoothVanishingIdealAlgEquiv I x (Ideal.Quotient.mk (smoothVanishingIdeal I x) f) =
      f x := by
  change (ContMDiffMap.evalAlgHom x) f = f x
  exact ContMDiffMap.evalAlgHom_apply ℝ x f

/-- The inverse of `TauCeti.quotientSmoothVanishingIdealAlgEquiv` sends a real scalar `c` to the
coset of the constant function `c`. -/
@[simp] theorem quotientSmoothVanishingIdealAlgEquiv_symm_apply (x : M) (c : ℝ) :
    (quotientSmoothVanishingIdealAlgEquiv I x).symm c =
      Ideal.Quotient.mk (smoothVanishingIdeal I x) (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) := (rfl)

/-- The vanishing ideal of smooth real-valued functions at any point `x : M` is maximal in
`C^∞⟮I, M; ℝ⟯`. -/
instance instIsMaximalSmoothVanishingIdeal (I : ModelWithCorners ℝ E H) (x : M) :
    (smoothVanishingIdeal I x).IsMaximal :=
  Ideal.Quotient.maximal_of_isField (smoothVanishingIdeal I x)
    (MulEquiv.isField (Field.toIsField ℝ)
      (quotientSmoothVanishingIdealAlgEquiv I x).toRingEquiv.toMulEquiv)

/-- On a compact charted space `M`, every maximal ideal of `C^∞⟮I, M; ℝ⟯` is the vanishing ideal of
some point `x : M`. -/
theorem exists_eq_smoothVanishingIdeal_of_isMaximal [CompactSpace M]
    {𝔪 : Ideal C^∞⟮I, M; ℝ⟯} (h𝔪 : 𝔪.IsMaximal) : ∃ x : M, 𝔪 = smoothVanishingIdeal I x := by
  obtain ⟨x, hx⟩ := ContMDiffMap.exists_le_ker_evalRingHom_of_ne_top h𝔪.ne_top
  rw [ContMDiffMap.ker_evalRingHom_eq_smoothVanishingIdeal] at hx
  exact ⟨x, h𝔪.eq_of_le (instIsMaximalSmoothVanishingIdeal I x).ne_top hx⟩

/-- On a compact charted space `M`, an ideal of `C^∞⟮I, M; ℝ⟯` is maximal if and only if it is the
vanishing ideal of some point of `M`. -/
theorem isMaximal_iff_exists_eq_smoothVanishingIdeal [CompactSpace M] {𝔪 : Ideal C^∞⟮I, M; ℝ⟯} :
    𝔪.IsMaximal ↔ ∃ x : M, 𝔪 = smoothVanishingIdeal I x :=
  ⟨exists_eq_smoothVanishingIdeal_of_isMaximal,
    fun ⟨x, hx⟩ ↦ hx ▸ instIsMaximalSmoothVanishingIdeal I x⟩

end VanishingIdealMaximal

section MaximalIdealBijection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The vanishing-ideal assignment `x ↦ TauCeti.smoothVanishingIdeal I x` is injective on a
finite-dimensional Hausdorff smooth manifold. -/
theorem smoothVanishingIdeal_injective : Function.Injective (smoothVanishingIdeal I (M := M)) := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, -, hfx, hfy⟩ :=
    ContMDiffMap.exists_mem_compactSupportIdeal_apply_eq_one_apply_eq_zero I hne
  have hmem : f ∈ smoothVanishingIdeal I y := mem_smoothVanishingIdeal_iff.mpr hfy
  rw [← hxy, mem_smoothVanishingIdeal_iff, hfx] at hmem
  exact one_ne_zero hmem

variable {I}

/-- Point vanishing ideals at `x` and `y` agree if and only if `x = y`. -/
@[simp] theorem smoothVanishingIdeal_inj {x y : M} :
    smoothVanishingIdeal I x = smoothVanishingIdeal I y ↔ x = y :=
  (smoothVanishingIdeal_injective I).eq_iff

variable (I M) in
/-- On a compact finite-dimensional Hausdorff smooth manifold `M`, sending `x : M` to
`TauCeti.smoothVanishingIdeal I x` is a bijection onto the maximal ideals of `C^∞⟮I, M; ℝ⟯`. -/
noncomputable def smoothMaximalIdealEquiv [CompactSpace M] :
    M ≃ {𝔪 : Ideal C^∞⟮I, M; ℝ⟯ // 𝔪.IsMaximal} :=
  Equiv.ofBijective (fun x ↦ ⟨smoothVanishingIdeal I x, instIsMaximalSmoothVanishingIdeal I x⟩)
    ⟨fun _ _ h ↦ smoothVanishingIdeal_injective I (Subtype.ext_iff.mp h),
      fun 𝔪 ↦ (exists_eq_smoothVanishingIdeal_of_isMaximal 𝔪.2).imp fun _ hx ↦ Subtype.ext hx.symm⟩

/-- `TauCeti.smoothMaximalIdealEquiv` sends `x : M` to its vanishing ideal bundled with
maximality. -/
@[simp] theorem smoothMaximalIdealEquiv_apply [CompactSpace M] (x : M) :
    smoothMaximalIdealEquiv I M x =
      ⟨smoothVanishingIdeal I x, instIsMaximalSmoothVanishingIdeal I x⟩ := (rfl)

/-- The vanishing ideal at `(TauCeti.smoothMaximalIdealEquiv I M).symm 𝔪` recovers `𝔪`. -/
@[simp] theorem smoothVanishingIdeal_smoothMaximalIdealEquiv_symm [CompactSpace M]
    (𝔪 : {𝔪 : Ideal C^∞⟮I, M; ℝ⟯ // 𝔪.IsMaximal}) :
    smoothVanishingIdeal I ((smoothMaximalIdealEquiv I M).symm 𝔪) = 𝔪.1 :=
  congrArg Subtype.val ((smoothMaximalIdealEquiv I M).apply_symm_apply 𝔪)

/-- The inverse of `TauCeti.smoothMaximalIdealEquiv` sends a maximal ideal `𝔪` to `x` if and only
if `𝔪` equals `TauCeti.smoothVanishingIdeal I x`. -/
theorem smoothMaximalIdealEquiv_symm_apply_eq_iff [CompactSpace M]
    {𝔪 : {𝔪 : Ideal C^∞⟮I, M; ℝ⟯ // 𝔪.IsMaximal}} {x : M} :
    (smoothMaximalIdealEquiv I M).symm 𝔪 = x ↔ 𝔪.1 = smoothVanishingIdeal I x := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, smoothMaximalIdealEquiv_apply]

end MaximalIdealBijection

end TauCeti

/-! ### 3. Milnor's exercise and smooth map / diffeomorphism reconstruction -/

namespace ContMDiffMap

section CompactCharacters

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

/-- On a compact charted space `M`, every unital `ℝ`-algebra character `C^n⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ` is
evaluation at some point of `M`. -/
theorem evalAlgHom_surjective {n : ℕ∞ω} :
    Function.Surjective (evalAlgHom (I := I) (M := M) (n := n) (A := ℝ)) := by
  intro χ
  have hker : RingHom.ker (χ : C^n⟮I, M; ℝ⟯ →+* ℝ) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, RingHom.mem_ker, RingHom.coe_coe, map_one]
    exact one_ne_zero
  obtain ⟨x, hx⟩ := exists_le_ker_evalRingHom_of_ne_top hker
  refine ⟨x, AlgHom.ext fun f ↦ ?_⟩
  have hmem := hx (χ.sub_algebraMap_apply_mem_ker f)
  rw [RingHom.mem_ker, evalRingHom_apply] at hmem
  have hfx : f x - χ f = 0 := by simpa using hmem
  rw [evalAlgHom_apply, sub_eq_zero.mp hfx]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- On a compact finite-dimensional Hausdorff smooth manifold `M`, point evaluation
`x ↦ ContMDiffMap.evalAlgHom x` is bijective from `M` onto `C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ`. -/
theorem evalAlgHom_bijective :
    Function.Bijective (evalAlgHom (I := I) (M := M) (n := ∞) (A := ℝ)) :=
  ⟨evalAlgHom_injective, evalAlgHom_surjective⟩

variable (I M) in
/-- Milnor's character equivalence: a compact finite-dimensional Hausdorff smooth manifold `M` is in
canonical bijection with the `ℝ`-algebra characters `C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ` via point evaluation. -/
noncomputable def evalAlgHomEquiv : M ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ) :=
  Equiv.ofBijective evalAlgHom evalAlgHom_bijective

/-- `ContMDiffMap.evalAlgHomEquiv` sends a point `x : M` to point evaluation at `x`. -/
@[simp] theorem evalAlgHomEquiv_apply (x : M) : evalAlgHomEquiv I M x = evalAlgHom x := (rfl)

/-- Point evaluation at `(ContMDiffMap.evalAlgHomEquiv I M).symm χ` recovers the character `χ`. -/
@[simp] theorem evalAlgHom_evalAlgHomEquiv_symm (χ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ) :
    evalAlgHom ((evalAlgHomEquiv I M).symm χ) = χ := (evalAlgHomEquiv I M).apply_symm_apply χ

/-- The inverse of `ContMDiffMap.evalAlgHomEquiv` sends point evaluation at `x` back to `x`. -/
@[simp] theorem evalAlgHomEquiv_symm_evalAlgHom (x : M) :
    (evalAlgHomEquiv I M).symm (evalAlgHom x) = x := (evalAlgHomEquiv I M).symm_apply_apply x

/-- Evaluating a smooth function `f` on `M` at `(ContMDiffMap.evalAlgHomEquiv I M).symm χ` equals
`χ f`. -/
@[simp] theorem apply_evalAlgHomEquiv_symm (f : C^∞⟮I, M; ℝ⟯) (χ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ) :
    f ((evalAlgHomEquiv I M).symm χ) = χ f := by
  simpa only [evalAlgHom_apply] using DFunLike.congr_fun (evalAlgHom_evalAlgHomEquiv_symm χ) f

/-- The inverse of `ContMDiffMap.evalAlgHomEquiv` sends a character `χ` to `x` if and only if `χ`
evaluates every smooth function at `x`. -/
theorem evalAlgHomEquiv_symm_apply_eq_iff {χ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ} {x : M} :
    (evalAlgHomEquiv I M).symm χ = x ↔ ∀ f : C^∞⟮I, M; ℝ⟯, χ f = f x := by
  rw [Equiv.symm_apply_eq, evalAlgHomEquiv_apply, AlgHom.ext_iff]
  exact forall_congr' fun f ↦ by rw [evalAlgHom_apply, eq_comm]

end CompactCharacters

section ModelCharacters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space `E`, every `ℝ`-algebra character
`χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ` equals point evaluation at `∑ i, χ (b.smoothCoord i) • b i` for any
finite basis `b` of `E`. -/
theorem evalAlgHom_sum_smoothCoord_eq {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ) :
    evalAlgHom (∑ i, χ (b.smoothCoord i) • b i) = χ := by
  classical
  set x : E := ∑ i, χ (b.smoothCoord i) • b i
  have hcoord (j : ι) : evalAlgHom x (b.smoothCoord j) = χ (b.smoothCoord j) := by
    rw [evalAlgHom_apply, b.smoothCoord_apply, map_sum]
    simp [b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hle : TauCeti.smoothVanishingIdeal 𝓘(ℝ, E) x ≤ RingHom.ker χ := by
    rw [b.smoothVanishingIdeal_eq_span x, Ideal.span_le, Set.range_subset_iff]
    exact fun i ↦ hcoord i ▸ χ.sub_algebraMap_apply_mem_ker (b.smoothCoord i)
  refine AlgHom.ext fun f ↦ ?_
  have hf : f - algebraMap ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ (f x) ∈ TauCeti.smoothVanishingIdeal 𝓘(ℝ, E) x := by
    rw [TauCeti.mem_smoothVanishingIdeal_iff]
    simp
  have hfx : χ f - f x = 0 := by simpa using RingHom.mem_ker.mp (hle hf)
  rw [evalAlgHom_apply, (sub_eq_zero.mp hfx).symm]

variable (E) in
/-- On a finite-dimensional real normed space `E` (without compactness), point evaluation identifies
`E` with `C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ`, with explicit inverse determined by `Module.finBasis ℝ E`. -/
noncomputable def modelEvalAlgHomEquiv : E ≃ (C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ) where
  toFun := evalAlgHom
  invFun χ := ∑ i, χ ((Module.finBasis ℝ E).smoothCoord i) • Module.finBasis ℝ E i
  left_inv x := by
    simp only [evalAlgHom_apply, Module.Basis.smoothCoord_apply]
    exact (Module.finBasis ℝ E).sum_repr x
  right_inv := evalAlgHom_sum_smoothCoord_eq (Module.finBasis ℝ E)

/-- Point evaluation `x ↦ ContMDiffMap.evalAlgHom x` is bijective on any finite-dimensional real
normed space `E`. -/
theorem modelEvalAlgHom_bijective :
    Function.Bijective (evalAlgHom (I := 𝓘(ℝ, E)) (M := E) (n := ∞) (A := ℝ)) :=
  (modelEvalAlgHomEquiv E).bijective

/-- `ContMDiffMap.modelEvalAlgHomEquiv` sends a point `x : E` to point evaluation at `x`. -/
@[simp] theorem modelEvalAlgHomEquiv_apply (x : E) :
    modelEvalAlgHomEquiv E x = evalAlgHom x := (rfl)

/-- Definitional formula for `(ContMDiffMap.modelEvalAlgHomEquiv E).symm` in terms of
`Module.finBasis ℝ E`. -/
theorem modelEvalAlgHomEquiv_symm_def (χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ) :
    (modelEvalAlgHomEquiv E).symm χ =
      ∑ i, χ ((Module.finBasis ℝ E).smoothCoord i) • Module.finBasis ℝ E i := (rfl)

/-- Point evaluation at `(ContMDiffMap.modelEvalAlgHomEquiv E).symm χ` recovers the character
`χ`. -/
@[simp] theorem evalAlgHom_modelEvalAlgHomEquiv_symm (χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ) :
    evalAlgHom ((modelEvalAlgHomEquiv E).symm χ) = χ := (modelEvalAlgHomEquiv E).apply_symm_apply χ

/-- The inverse of `ContMDiffMap.modelEvalAlgHomEquiv` sends point evaluation at `x` back to `x`. -/
@[simp] theorem modelEvalAlgHomEquiv_symm_evalAlgHom (x : E) :
    (modelEvalAlgHomEquiv E).symm (evalAlgHom x) = x := (modelEvalAlgHomEquiv E).symm_apply_apply x

/-- Evaluating a smooth function `f` on `E` at `(ContMDiffMap.modelEvalAlgHomEquiv E).symm χ`
equals `χ f`. -/
@[simp]
theorem apply_modelEvalAlgHomEquiv_symm (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ) :
    f ((modelEvalAlgHomEquiv E).symm χ) = χ f := by
  simpa only [evalAlgHom_apply] using
    DFunLike.congr_fun (evalAlgHom_modelEvalAlgHomEquiv_symm χ) f

/-- For any finite basis `b` of `E`, the inverse of `ContMDiffMap.modelEvalAlgHomEquiv E` sends a
character `χ` to `∑ i, χ (b.smoothCoord i) • b i`. -/
theorem modelEvalAlgHomEquiv_symm_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ) :
    (modelEvalAlgHomEquiv E).symm χ = ∑ i, χ (b.smoothCoord i) • b i := by
  apply (modelEvalAlgHomEquiv E).injective
  rw [Equiv.apply_symm_apply, modelEvalAlgHomEquiv_apply, evalAlgHom_sum_smoothCoord_eq b]

end ModelCharacters

section MapReconstructionHelper

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private noncomputable def compRightAlgHomInvOfCharEquiv (e : M ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ))
    (hsmooth : ∀ Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯,
      CMDiff ∞ (fun y : N ↦ e.symm ((evalAlgHom y).comp Φ)))
    (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) : C^∞⟮J, N; I, M⟯ :=
  ⟨fun y ↦ e.symm ((evalAlgHom y).comp Φ), hsmooth Φ⟩

private noncomputable def compRightAlgHomEquivOfCharEquiv (e : M ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ))
    (he : ∀ x, e x = evalAlgHom x)
    (hsmooth : ∀ Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯,
      CMDiff ∞ (fun y : N ↦ e.symm ((evalAlgHom y).comp Φ))) :
    C^∞⟮J, N; I, M⟯ ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) where
  toFun := compRightAlgHom ℝ ℝ
  invFun := compRightAlgHomInvOfCharEquiv e hsmooth
  left_inv φ := ContMDiffMap.ext fun y ↦ by
    have hcomp : (evalAlgHom y).comp (compRightAlgHom ℝ ℝ φ) = e (φ y) := by
      rw [he]
      ext f
      simp
    change e.symm ((evalAlgHom y).comp (compRightAlgHom ℝ ℝ φ)) = φ y
    rw [hcomp, e.symm_apply_apply]
  right_inv Φ := AlgHom.ext fun f ↦ ContMDiffMap.ext fun y ↦ by
    rw [compRightAlgHom_apply, ContMDiffMap.comp_apply]
    change f (e.symm ((evalAlgHom y).comp Φ)) = Φ f y
    have h := DFunLike.congr_fun (e.apply_symm_apply ((evalAlgHom y).comp Φ)) f
    simpa only [he, evalAlgHom_apply, AlgHom.comp_apply] using h

end MapReconstructionHelper

section MapReconstruction

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

private theorem contMDiff_evalAlgHomEquiv_symm_comp (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    CMDiff ∞ (fun y : N ↦ (evalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ)) := fun y₀ ↦ by
  set φ : N → M := fun y ↦ (evalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ)
  have hcont : ContinuousAt φ y₀ := Filter.tendsto_def.mpr fun U hU ↦ by
    obtain ⟨f, -, hsupp, hfy₀⟩ := exists_mem_compactSupportIdeal_eq_one_of_mem_nhds I hU
    have hy₀ : Φ f y₀ ≠ 0 := by
      have hval := apply_evalAlgHomEquiv_symm f ((evalAlgHom y₀).comp Φ)
      rw [AlgHom.comp_apply, evalAlgHom_apply, hfy₀] at hval
      exact hval ▸ one_ne_zero
    refine Filter.mem_of_superset
      ((isOpen_compl_singleton.preimage (Φ f).contMDiff.continuous).mem_nhds hy₀)
      fun y hy ↦ hsupp (subset_tsupport _ ?_)
    change f (φ y) ≠ 0
    rwa [apply_evalAlgHomEquiv_symm, AlgHom.comp_apply, evalAlgHom_apply]
  rw [contMDiffAt_iff_target]
  refine ⟨hcont, ?_⟩
  obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) (φ y₀)
  let b := Module.finBasis ℝ E
  let g : N → E := fun y ↦ ∑ i, Φ ((b.smoothCoord i).comp F) y • b i
  have hg : CMDiff ∞ g :=
    ContMDiff.sum fun i _ ↦ (Φ ((b.smoothCoord i).comp F)).contMDiff.smul contMDiff_const
  have hgF (y : N) : g y = F (φ y) := by
    have hpull (i : Fin (Module.finrank ℝ E)) :
        Φ ((b.smoothCoord i).comp F) y = b.coord i (F (φ y)) := by
      have h := apply_evalAlgHomEquiv_symm ((b.smoothCoord i).comp F) ((evalAlgHom y).comp Φ)
      simpa only [φ, AlgHom.comp_apply, evalAlgHom_apply, ContMDiffMap.comp_apply,
        b.smoothCoord_apply] using h.symm
    simp_rw [g, hpull]
    exact b.sum_repr (F (φ y))
  have hev : (extChartAt I (φ y₀) ∘ φ) =ᶠ[𝓝 y₀] g := by
    filter_upwards [hcont.eventually hF] with y hy
    simp only [Function.comp_apply, hgF y, hy]
  exact (hg y₀).congr_of_eventuallyEq hev

variable (J N I M) in
/-- Precomposition `φ ↦ ContMDiffMap.compRightAlgHom ℝ ℝ φ` identifies smooth maps `N → M` from any
charted space `N` into a compact finite-dimensional Hausdorff smooth manifold `M` with unital
`ℝ`-algebra homomorphisms `C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯`. -/
noncomputable def compRightAlgHomEquiv :
    C^∞⟮J, N; I, M⟯ ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  compRightAlgHomEquivOfCharEquiv (evalAlgHomEquiv I M) (evalAlgHomEquiv_apply (I := I) (M := M))
    contMDiff_evalAlgHomEquiv_symm_comp

/-- Precomposition `φ ↦ ContMDiffMap.compRightAlgHom ℝ ℝ φ` is bijective from `C^∞⟮J, N; I, M⟯` onto
`C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯` for any charted space `N` and compact finite-dimensional Hausdorff
smooth manifold `M`. -/
theorem compRightAlgHom_bijective :
    Function.Bijective
      (compRightAlgHom ℝ ℝ : C^∞⟮J, N; I, M⟯ → C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  (compRightAlgHomEquiv J N I M).bijective

/-- `ContMDiffMap.compRightAlgHomEquiv` acts by precomposition
`ContMDiffMap.compRightAlgHom ℝ ℝ`. -/
@[simp] theorem compRightAlgHomEquiv_apply (φ : C^∞⟮J, N; I, M⟯) :
    compRightAlgHomEquiv J N I M φ = compRightAlgHom ℝ ℝ φ := (rfl)

/-- Pointwise evaluation of the smooth map `N → M` reconstructed from an algebra homomorphism
`Φ`. -/
@[simp]
theorem compRightAlgHomEquiv_symm_apply_apply (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) (y : N) :
    (compRightAlgHomEquiv J N I M).symm Φ y = (evalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ) :=
  (rfl)

/-- Precomposition along the smooth map reconstructed from `Φ` recovers `Φ`. -/
@[simp] theorem compRightAlgHom_compRightAlgHomEquiv_symm (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    compRightAlgHom ℝ ℝ ((compRightAlgHomEquiv J N I M).symm Φ) = Φ :=
  (compRightAlgHomEquiv J N I M).apply_symm_apply Φ

/-- Reconstructing a smooth map from its pullback algebra homomorphism recovers `φ`. -/
@[simp] theorem compRightAlgHomEquiv_symm_compRightAlgHom (φ : C^∞⟮J, N; I, M⟯) :
    (compRightAlgHomEquiv J N I M).symm (compRightAlgHom ℝ ℝ φ) = φ :=
  (compRightAlgHomEquiv J N I M).symm_apply_apply φ

/-- Composing a smooth function `f` on `M` with the map reconstructed from `Φ` gives `Φ f`. -/
@[simp]
theorem comp_compRightAlgHomEquiv_symm (f : C^∞⟮I, M; ℝ⟯) (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    f.comp ((compRightAlgHomEquiv J N I M).symm Φ) = Φ f := by
  simpa only [compRightAlgHom_apply] using
    DFunLike.congr_fun (compRightAlgHom_compRightAlgHomEquiv_symm Φ) f

/-- `ContMDiffMap.compRightAlgHomEquiv` sends the identity smooth map to `AlgHom.id`. -/
theorem compRightAlgHomEquiv_id :
    compRightAlgHomEquiv I M I M ContMDiffMap.id = AlgHom.id ℝ C^∞⟮I, M; ℝ⟯ := by
  rw [compRightAlgHomEquiv_apply, compRightAlgHom_id]

/-- `(ContMDiffMap.compRightAlgHomEquiv I M I M).symm` sends `AlgHom.id` to `ContMDiffMap.id`. -/
@[simp] theorem compRightAlgHomEquiv_symm_id :
    (compRightAlgHomEquiv I M I M).symm (AlgHom.id ℝ C^∞⟮I, M; ℝ⟯) = ContMDiffMap.id := by
  rw [← compRightAlgHom_id (𝕜 := ℝ) (A := ℝ), compRightAlgHomEquiv_symm_compRightAlgHom]

/-- Contravariant functoriality of `ContMDiffMap.compRightAlgHomEquiv` under smooth composition. -/
theorem compRightAlgHomEquiv_comp (φ : C^∞⟮J, N; I, M⟯) (ψ : C^∞⟮K, P; J, N⟯) :
    compRightAlgHomEquiv K P I M (φ.comp ψ) =
      (compRightAlgHom ℝ ℝ ψ).comp (compRightAlgHomEquiv J N I M φ) := by
  rw [compRightAlgHomEquiv_apply, compRightAlgHomEquiv_apply, compRightAlgHom_comp]

/-- Contravariant functoriality of `(ContMDiffMap.compRightAlgHomEquiv _ _ _ _).symm` under
composition of `ℝ`-algebra homomorphisms. -/
theorem compRightAlgHomEquiv_symm_comp [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [CompactSpace N]
    [T2Space N] (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) (Ψ : C^∞⟮J, N; ℝ⟯ →ₐ[ℝ] C^∞⟮K, P; ℝ⟯) :
    (compRightAlgHomEquiv K P I M).symm (Ψ.comp Φ) =
      ((compRightAlgHomEquiv J N I M).symm Φ).comp ((compRightAlgHomEquiv K P J N).symm Ψ) := by
  apply (compRightAlgHomEquiv K P I M).injective
  rw [Equiv.apply_symm_apply, compRightAlgHomEquiv_apply, compRightAlgHom_comp,
    compRightAlgHom_compRightAlgHomEquiv_symm, compRightAlgHom_compRightAlgHomEquiv_symm]

end MapReconstruction

section ModelMapReconstruction

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (J N E) in
/-- Precomposition `φ ↦ ContMDiffMap.compRightAlgHom ℝ ℝ φ` identifies smooth maps `N → E` from any
charted space `N` into a finite-dimensional real normed space `E` (without compactness) with unital
`ℝ`-algebra homomorphisms `C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯`. -/
noncomputable def modelCompRightAlgHomEquiv :
    C^∞⟮J, N; 𝓘(ℝ, E), E⟯ ≃ (C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  compRightAlgHomEquivOfCharEquiv (modelEvalAlgHomEquiv E) (modelEvalAlgHomEquiv_apply (E := E))
    fun Φ ↦ by
      simp_rw [modelEvalAlgHomEquiv_symm_def, AlgHom.comp_apply, evalAlgHom_apply]
      exact ContMDiff.sum fun i _ ↦
        (Φ ((Module.finBasis ℝ E).smoothCoord i)).contMDiff.smul contMDiff_const

/-- Precomposition `φ ↦ ContMDiffMap.compRightAlgHom ℝ ℝ φ` is bijective between smooth maps
`C^∞⟮J, N; 𝓘(ℝ, E), E⟯` and unital `ℝ`-algebra homomorphisms `C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯`
for any charted space `N` and finite-dimensional real normed space `E`. -/
theorem modelCompRightAlgHom_bijective :
    Function.Bijective
      (compRightAlgHom ℝ ℝ : C^∞⟮J, N; 𝓘(ℝ, E), E⟯ → C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  (modelCompRightAlgHomEquiv J N E).bijective

/-- `ContMDiffMap.modelCompRightAlgHomEquiv` acts by precomposition
`ContMDiffMap.compRightAlgHom ℝ ℝ`. -/
@[simp] theorem modelCompRightAlgHomEquiv_apply (φ : C^∞⟮J, N; 𝓘(ℝ, E), E⟯) :
    modelCompRightAlgHomEquiv J N E φ = compRightAlgHom ℝ ℝ φ := (rfl)

/-- Pointwise evaluation of the smooth map `N → E` reconstructed from an algebra homomorphism
`Φ`. -/
@[simp] theorem modelCompRightAlgHomEquiv_symm_apply_apply
    (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) (y : N) :
    (modelCompRightAlgHomEquiv J N E).symm Φ y =
      (modelEvalAlgHomEquiv E).symm ((evalAlgHom y).comp Φ) := (rfl)

/-- Precomposition along the smooth map `N → E` reconstructed from `Φ` recovers `Φ`. -/
@[simp] theorem compRightAlgHom_modelCompRightAlgHomEquiv_symm
    (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    compRightAlgHom ℝ ℝ ((modelCompRightAlgHomEquiv J N E).symm Φ) = Φ :=
  (modelCompRightAlgHomEquiv J N E).apply_symm_apply Φ

/-- Reconstructing a smooth map `N → E` from its pullback algebra homomorphism recovers `φ`. -/
@[simp] theorem modelCompRightAlgHomEquiv_symm_compRightAlgHom (φ : C^∞⟮J, N; 𝓘(ℝ, E), E⟯) :
    (modelCompRightAlgHomEquiv J N E).symm (compRightAlgHom ℝ ℝ φ) = φ :=
  (modelCompRightAlgHomEquiv J N E).symm_apply_apply φ

/-- Composing a smooth function `f` on `E` with the map reconstructed from `Φ` gives `Φ f`. -/
@[simp] theorem comp_modelCompRightAlgHomEquiv_symm (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    f.comp ((modelCompRightAlgHomEquiv J N E).symm Φ) = Φ f := by
  simpa only [compRightAlgHom_apply] using
    DFunLike.congr_fun (compRightAlgHom_modelCompRightAlgHomEquiv_symm Φ) f

/-- For any finite basis `b` of `E`, the smooth map `N → E` reconstructed from an `ℝ`-algebra
homomorphism `Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯` takes the value
`∑ i, Φ (b.smoothCoord i) y • b i` at `y : N`. -/
theorem modelCompRightAlgHomEquiv_symm_apply_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) (y : N) :
    (modelCompRightAlgHomEquiv J N E).symm Φ y = ∑ i, Φ (b.smoothCoord i) y • b i := by
  rw [modelCompRightAlgHomEquiv_symm_apply_apply, modelEvalAlgHomEquiv_symm_eq_sum b]
  simp

/-- `ContMDiffMap.modelCompRightAlgHomEquiv` sends the identity smooth map to `AlgHom.id`. -/
theorem modelCompRightAlgHomEquiv_id :
    modelCompRightAlgHomEquiv 𝓘(ℝ, E) E E ContMDiffMap.id = AlgHom.id ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := by
  rw [modelCompRightAlgHomEquiv_apply, compRightAlgHom_id]

/-- `(ContMDiffMap.modelCompRightAlgHomEquiv 𝓘(ℝ, E) E E).symm` sends `AlgHom.id` to
`ContMDiffMap.id`. -/
@[simp] theorem modelCompRightAlgHomEquiv_symm_id :
    (modelCompRightAlgHomEquiv 𝓘(ℝ, E) E E).symm (AlgHom.id ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯) =
      ContMDiffMap.id := by
  rw [← compRightAlgHom_id (𝕜 := ℝ) (A := ℝ), modelCompRightAlgHomEquiv_symm_compRightAlgHom]

/-- Contravariant functoriality of `ContMDiffMap.modelCompRightAlgHomEquiv` under smooth
composition. -/
theorem modelCompRightAlgHomEquiv_comp (φ : C^∞⟮J, N; 𝓘(ℝ, E), E⟯) (ψ : C^∞⟮K, P; J, N⟯) :
    modelCompRightAlgHomEquiv K P E (φ.comp ψ) =
      (compRightAlgHom ℝ ℝ ψ).comp (modelCompRightAlgHomEquiv J N E φ) := by
  rw [modelCompRightAlgHomEquiv_apply, modelCompRightAlgHomEquiv_apply, compRightAlgHom_comp]

/-- Contravariant functoriality of `(ContMDiffMap.modelCompRightAlgHomEquiv _ _ _).symm` under
composition of `ℝ`-algebra homomorphisms. -/
theorem modelCompRightAlgHomEquiv_symm_comp [FiniteDimensional ℝ E']
    (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯)
    (Ψ : C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯ →ₐ[ℝ] C^∞⟮K, P; ℝ⟯) :
    (modelCompRightAlgHomEquiv K P E).symm (Ψ.comp Φ) =
      ((modelCompRightAlgHomEquiv 𝓘(ℝ, E') E' E).symm Φ).comp
        ((modelCompRightAlgHomEquiv K P E').symm Ψ) := by
  apply (modelCompRightAlgHomEquiv K P E).injective
  rw [Equiv.apply_symm_apply, modelCompRightAlgHomEquiv_apply, compRightAlgHom_comp,
    compRightAlgHom_modelCompRightAlgHomEquiv_symm,
    compRightAlgHom_modelCompRightAlgHomEquiv_symm]

end ModelMapReconstruction

end ContMDiffMap

namespace Diffeomorph

open ContMDiffMap

section Helper

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private noncomputable def compRightAlgEquivOfEquiv
    (e₁ : C^∞⟮J, N; I, M⟯ ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯))
    (e₂ : C^∞⟮I, M; J, N⟯ ≃ (C^∞⟮J, N; ℝ⟯ →ₐ[ℝ] C^∞⟮I, M; ℝ⟯))
    (he₁ : ∀ φ, e₁ φ = compRightAlgHom ℝ ℝ φ) (he₂ : ∀ ψ, e₂ ψ = compRightAlgHom ℝ ℝ ψ)
    (hinjN : Function.Injective (evalAlgHom (I := J) (M := N) (n := ∞) (A := ℝ)))
    (hinjM : Function.Injective (evalAlgHom (I := I) (M := M) (n := ∞) (A := ℝ))) :
    (N ≃ₘ^∞⟮J, I⟯ M) ≃ (C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) where
  toFun := compRightAlgEquiv ℝ ℝ
  invFun Φ :=
    { toFun := e₁.symm Φ.toAlgHom
      invFun := e₂.symm Φ.symm.toAlgHom
      left_inv y := hinjN <| AlgHom.ext fun f ↦ by
        have h₂ := DFunLike.congr_fun (e₂.apply_symm_apply Φ.symm.toAlgHom) f
        have h₁ := DFunLike.congr_fun (e₁.apply_symm_apply Φ.toAlgHom) (Φ.symm f)
        rw [he₂, compRightAlgHom_apply] at h₂
        rw [he₁, compRightAlgHom_apply] at h₁
        rw [evalAlgHom_apply, evalAlgHom_apply]
        exact (DFunLike.congr_fun h₂ _).trans
          ((DFunLike.congr_fun h₁ y).trans (congrArg (· y) (Φ.apply_symm_apply f)))
      right_inv x := hinjM <| AlgHom.ext fun f ↦ by
        have h₁ := DFunLike.congr_fun (e₁.apply_symm_apply Φ.toAlgHom) f
        have h₂ := DFunLike.congr_fun (e₂.apply_symm_apply Φ.symm.toAlgHom) (Φ f)
        rw [he₁, compRightAlgHom_apply] at h₁
        rw [he₂, compRightAlgHom_apply] at h₂
        rw [evalAlgHom_apply, evalAlgHom_apply]
        exact (DFunLike.congr_fun h₁ _).trans
          ((DFunLike.congr_fun h₂ x).trans (congrArg (· x) (Φ.symm_apply_apply f)))
      contMDiff_toFun := (e₁.symm Φ.toAlgHom).contMDiff
      contMDiff_invFun := (e₂.symm Φ.symm.toAlgHom).contMDiff }
  left_inv φ := by
    have hφ : (compRightAlgEquiv ℝ ℝ φ).toAlgHom = e₁ φ.toContMDiffMap := by
      rw [he₁]
      ext f y
      simp
    ext y
    change e₁.symm (compRightAlgEquiv ℝ ℝ φ).toAlgHom y = φ y
    rw [hφ, e₁.symm_apply_apply]
    rfl
  right_inv Φ := AlgEquiv.ext fun f ↦ ContMDiffMap.ext fun y ↦ by
    rw [compRightAlgEquiv_apply]
    have h₁ := DFunLike.congr_fun (e₁.apply_symm_apply Φ.toAlgHom) f
    rw [he₁, compRightAlgHom_apply] at h₁
    exact DFunLike.congr_fun h₁ y

end Helper

section CompactDiffeomorph

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P] [IsManifold K ∞ P] [CompactSpace P] [T2Space P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N] [T2Space N]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

variable (J N I M) in
/-- Precomposition `φ ↦ Diffeomorph.compRightAlgEquiv ℝ ℝ φ` identifies smooth diffeomorphisms
`N ≃ₘ^∞⟮J, I⟯ M` between compact finite-dimensional Hausdorff smooth manifolds with `ℝ`-algebra
isomorphisms `C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯`. -/
noncomputable def compRightAlgEquivEquiv :
    (N ≃ₘ^∞⟮J, I⟯ M) ≃ (C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  compRightAlgEquivOfEquiv (compRightAlgHomEquiv J N I M) (compRightAlgHomEquiv I M J N)
    (compRightAlgHomEquiv_apply (J := J) (N := N) (I := I) (M := M))
    (compRightAlgHomEquiv_apply (J := I) (N := M) (I := J) (M := N))
    evalAlgHom_injective evalAlgHom_injective

/-- Precomposition `φ ↦ Diffeomorph.compRightAlgEquiv ℝ ℝ φ` is bijective between smooth
diffeomorphisms `N ≃ₘ^∞⟮J, I⟯ M` and `ℝ`-algebra isomorphisms `C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯`
for compact finite-dimensional Hausdorff smooth manifolds `M` and `N`. -/
theorem compRightAlgEquiv_bijective :
    Function.Bijective
      (compRightAlgEquiv ℝ ℝ : (N ≃ₘ^∞⟮J, I⟯ M) → C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  (compRightAlgEquivEquiv J N I M).bijective

/-- `Diffeomorph.compRightAlgEquivEquiv` acts by precomposition `Diffeomorph.compRightAlgEquiv`. -/
@[simp] theorem compRightAlgEquivEquiv_apply (φ : N ≃ₘ^∞⟮J, I⟯ M) :
    compRightAlgEquivEquiv J N I M φ = compRightAlgEquiv ℝ ℝ φ := (rfl)

/-- The underlying smooth map of `(Diffeomorph.compRightAlgEquivEquiv J N I M).symm Φ` is the
smooth map reconstructed from `Φ.toAlgHom`. -/
@[simp] theorem toContMDiffMap_compRightAlgEquivEquiv_symm (Φ : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    ((compRightAlgEquivEquiv J N I M).symm Φ).toContMDiffMap =
      (compRightAlgHomEquiv J N I M).symm Φ.toAlgHom := (rfl)

/-- Inverting a reconstructed diffeomorphism corresponds to inverting the algebra isomorphism. -/
@[simp] theorem compRightAlgEquivEquiv_symm_symm (Φ : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    ((compRightAlgEquivEquiv J N I M).symm Φ).symm =
      (compRightAlgEquivEquiv I M J N).symm Φ.symm := (rfl)

/-- Precomposition along the diffeomorphism reconstructed from `Φ` recovers `Φ`. -/
@[simp]
theorem compRightAlgEquiv_compRightAlgEquivEquiv_symm (Φ : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    compRightAlgEquiv ℝ ℝ ((compRightAlgEquivEquiv J N I M).symm Φ) = Φ :=
  (compRightAlgEquivEquiv J N I M).apply_symm_apply Φ

/-- Reconstructing a diffeomorphism from its pullback algebra isomorphism recovers `φ`. -/
@[simp] theorem compRightAlgEquivEquiv_symm_compRightAlgEquiv (φ : N ≃ₘ^∞⟮J, I⟯ M) :
    (compRightAlgEquivEquiv J N I M).symm (compRightAlgEquiv ℝ ℝ φ) = φ :=
  (compRightAlgEquivEquiv J N I M).symm_apply_apply φ

/-- `Diffeomorph.compRightAlgEquivEquiv` sends `Diffeomorph.refl` to `AlgEquiv.refl`. -/
theorem compRightAlgEquivEquiv_refl :
    compRightAlgEquivEquiv I M I M (Diffeomorph.refl I M ∞) = AlgEquiv.refl := by ext f z; simp

/-- `(Diffeomorph.compRightAlgEquivEquiv I M I M).symm` sends `AlgEquiv.refl` to
`Diffeomorph.refl`. -/
@[simp] theorem compRightAlgEquivEquiv_symm_refl :
    (compRightAlgEquivEquiv I M I M).symm AlgEquiv.refl = Diffeomorph.refl I M ∞ := by
  rw [← compRightAlgEquivEquiv_refl, Equiv.symm_apply_apply]

/-- Contravariant functoriality of `Diffeomorph.compRightAlgEquivEquiv` under composition of
diffeomorphisms. -/
theorem compRightAlgEquivEquiv_trans (ψ : P ≃ₘ^∞⟮K, J⟯ N) (φ : N ≃ₘ^∞⟮J, I⟯ M) :
    compRightAlgEquivEquiv K P I M (ψ.trans φ) =
      (compRightAlgEquivEquiv J N I M φ).trans (compRightAlgEquivEquiv K P J N ψ) := by
  ext f z; simp

/-- Two compact finite-dimensional Hausdorff smooth manifolds `N` and `M` are `C^∞` diffeomorphic if
and only if their smooth function algebras `C^∞⟮I, M; ℝ⟯` and `C^∞⟮J, N; ℝ⟯` are isomorphic as
`ℝ`-algebras. -/
theorem nonempty_diffeomorph_iff_nonempty_algEquiv :
    Nonempty (N ≃ₘ^∞⟮J, I⟯ M) ↔ Nonempty (C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  (compRightAlgEquivEquiv J N I M).nonempty_congr

end CompactDiffeomorph

section ModelDiffeomorph

variable {E'' E' E : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E' E) in
/-- Precomposition `φ ↦ Diffeomorph.compRightAlgEquiv ℝ ℝ φ` identifies smooth diffeomorphisms
`E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E` between finite-dimensional real normed spaces with `ℝ`-algebra
isomorphisms `C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯`. -/
noncomputable def modelCompRightAlgEquivEquiv :
    (E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E) ≃
      (C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯) :=
  compRightAlgEquivOfEquiv (modelCompRightAlgHomEquiv 𝓘(ℝ, E') E' E)
    (modelCompRightAlgHomEquiv 𝓘(ℝ, E) E E')
    (modelCompRightAlgHomEquiv_apply (J := 𝓘(ℝ, E')) (N := E') (E := E))
    (modelCompRightAlgHomEquiv_apply (J := 𝓘(ℝ, E)) (N := E) (E := E'))
    modelEvalAlgHom_bijective.injective modelEvalAlgHom_bijective.injective

/-- Precomposition `φ ↦ Diffeomorph.compRightAlgEquiv ℝ ℝ φ` is bijective between smooth
diffeomorphisms `E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E` and `ℝ`-algebra isomorphisms
`C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯` for finite-dimensional real normed spaces `E` and
`E'`. -/
theorem modelCompRightAlgEquiv_bijective :
    Function.Bijective
      (compRightAlgEquiv ℝ ℝ :
        (E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E) →
          C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯) :=
  (modelCompRightAlgEquivEquiv E' E).bijective

/-- `Diffeomorph.modelCompRightAlgEquivEquiv` acts by precomposition
`Diffeomorph.compRightAlgEquiv ℝ ℝ`. -/
@[simp] theorem modelCompRightAlgEquivEquiv_apply (φ : E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E) :
    modelCompRightAlgEquivEquiv E' E φ = compRightAlgEquiv ℝ ℝ φ := (rfl)

/-- The underlying smooth map of `(Diffeomorph.modelCompRightAlgEquivEquiv E' E).symm Φ` is the
smooth map reconstructed from `Φ.toAlgHom`. -/
@[simp] theorem toContMDiffMap_modelCompRightAlgEquivEquiv_symm
    (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯) :
    ((modelCompRightAlgEquivEquiv E' E).symm Φ).toContMDiffMap =
      (modelCompRightAlgHomEquiv 𝓘(ℝ, E') E' E).symm Φ.toAlgHom := (rfl)

/-- Inverting a reconstructed model diffeomorphism corresponds to inverting the algebra
isomorphism. -/
@[simp] theorem modelCompRightAlgEquivEquiv_symm_symm
    (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯) :
    ((modelCompRightAlgEquivEquiv E' E).symm Φ).symm =
      (modelCompRightAlgEquivEquiv E E').symm Φ.symm := (rfl)

/-- Precomposition along the diffeomorphism reconstructed from `Φ` recovers `Φ`. -/
@[simp] theorem compRightAlgEquiv_modelCompRightAlgEquivEquiv_symm
    (Φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯) :
    compRightAlgEquiv ℝ ℝ ((modelCompRightAlgEquivEquiv E' E).symm Φ) = Φ :=
  (modelCompRightAlgEquivEquiv E' E).apply_symm_apply Φ

/-- Reconstructing a model diffeomorphism from its pullback algebra isomorphism recovers `φ`. -/
@[simp]
theorem modelCompRightAlgEquivEquiv_symm_compRightAlgEquiv (φ : E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E) :
    (modelCompRightAlgEquivEquiv E' E).symm (compRightAlgEquiv ℝ ℝ φ) = φ :=
  (modelCompRightAlgEquivEquiv E' E).symm_apply_apply φ

/-- `Diffeomorph.modelCompRightAlgEquivEquiv` sends `Diffeomorph.refl` to `AlgEquiv.refl`. -/
theorem modelCompRightAlgEquivEquiv_refl :
    modelCompRightAlgEquivEquiv E E (Diffeomorph.refl 𝓘(ℝ, E) E ∞) = AlgEquiv.refl := by
  ext f z; simp

/-- `(Diffeomorph.modelCompRightAlgEquivEquiv E E).symm` sends `AlgEquiv.refl` to
`Diffeomorph.refl`. -/
@[simp] theorem modelCompRightAlgEquivEquiv_symm_refl :
    (modelCompRightAlgEquivEquiv E E).symm AlgEquiv.refl = Diffeomorph.refl 𝓘(ℝ, E) E ∞ := by
  rw [← modelCompRightAlgEquivEquiv_refl, Equiv.symm_apply_apply]

/-- Contravariant functoriality of `Diffeomorph.modelCompRightAlgEquivEquiv` under composition of
diffeomorphisms. -/
theorem modelCompRightAlgEquivEquiv_trans (ψ : E'' ≃ₘ^∞⟮𝓘(ℝ, E''), 𝓘(ℝ, E')⟯ E')
    (φ : E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E) :
    modelCompRightAlgEquivEquiv E'' E (ψ.trans φ) =
      (modelCompRightAlgEquivEquiv E' E φ).trans (modelCompRightAlgEquivEquiv E'' E' ψ) := by
  ext f z; simp

/-- Two finite-dimensional real normed spaces `E'` and `E` are `C^∞` diffeomorphic if and only if
their smooth function algebras `C^∞⟮𝓘(ℝ, E), E; ℝ⟯` and `C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯` are isomorphic as
`ℝ`-algebras. -/
theorem nonempty_modelDiffeomorph_iff_nonempty_algEquiv :
    Nonempty (E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓘(ℝ, E)⟯ E) ↔
      Nonempty (C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ≃ₐ[ℝ] C^∞⟮𝓘(ℝ, E'), E'; ℝ⟯) :=
  (modelCompRightAlgEquivEquiv E' E).nonempty_congr

end ModelDiffeomorph

end Diffeomorph

/-! ### 4. Noncompact free maximal ideals and non-real residue fields -/

namespace TauCeti

section NoncompactFreeMaximal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On any noncompact finite-dimensional Hausdorff smooth manifold `M`, there exists a maximal ideal
of `C^∞⟮I, M; ℝ⟯` containing `ContMDiffMap.compactSupportIdeal I M` that differs from every point
vanishing ideal `TauCeti.smoothVanishingIdeal I x`. -/
theorem exists_isMaximal_compactSupportIdeal_le_and_ne_smoothVanishingIdeal [NoncompactSpace M] :
    ∃ 𝔪 : Ideal C^∞⟮I, M; ℝ⟯,
      𝔪.IsMaximal ∧ ContMDiffMap.compactSupportIdeal I M ≤ 𝔪 ∧
        ∀ x : M, 𝔪 ≠ smoothVanishingIdeal I x := by
  have hne : ContMDiffMap.compactSupportIdeal I M ≠ ⊤ :=
    ContMDiffMap.compactSupportIdeal_ne_top_iff.mpr ‹NoncompactSpace M›
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (ContMDiffMap.compactSupportIdeal I M) hne
  refine ⟨𝔪, h𝔪, hle, fun x hx ↦ ?_⟩
  obtain ⟨f, hf, -, hfx⟩ :=
    ContMDiffMap.exists_mem_compactSupportIdeal_eq_one_of_mem_nhds I (x := x) Filter.univ_mem
  have hf𝔪 : f ∈ 𝔪 := hle hf
  rw [hx, mem_smoothVanishingIdeal_iff, hfx] at hf𝔪
  exact one_ne_zero hf𝔪

end NoncompactFreeMaximal

section ModelFreeMaximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space `E`, the quotient of `C^∞⟮𝓘(ℝ, E), E; ℝ⟯` by any
maximal ideal distinct from all point vanishing ideals admits no unital `ℝ`-algebra homomorphism to
`ℝ`. -/
theorem isEmpty_quotient_algHom_of_forall_ne_smoothVanishingIdeal
    {𝔪 : Ideal C^∞⟮𝓘(ℝ, E), E; ℝ⟯} (h𝔪 : 𝔪.IsMaximal)
    (hne : ∀ x : E, 𝔪 ≠ smoothVanishingIdeal 𝓘(ℝ, E) x) :
    IsEmpty ((C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ⧸ 𝔪) →ₐ[ℝ] ℝ) := by
  refine ⟨fun ψ ↦ ?_⟩
  let χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₐ[ℝ] ℝ := ψ.comp (Ideal.Quotient.mkₐ ℝ 𝔪)
  let x : E := (ContMDiffMap.modelEvalAlgHomEquiv E).symm χ
  have hle : 𝔪 ≤ smoothVanishingIdeal 𝓘(ℝ, E) x := fun f hf ↦ by
    rw [mem_smoothVanishingIdeal_iff, ContMDiffMap.apply_modelEvalAlgHomEquiv_symm]
    change ψ (Ideal.Quotient.mk 𝔪 f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  exact hne x (h𝔪.eq_of_le (instIsMaximalSmoothVanishingIdeal 𝓘(ℝ, E) x).ne_top hle)

variable (E) in
/-- On any nontrivial finite-dimensional real normed space `E`, there exists a free maximal ideal of
`C^∞⟮𝓘(ℝ, E), E; ℝ⟯` whose quotient field admits no unital `ℝ`-algebra homomorphism to `ℝ`. -/
theorem exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom [Nontrivial E] :
    ∃ 𝔪 : Ideal C^∞⟮𝓘(ℝ, E), E; ℝ⟯,
      𝔪.IsMaximal ∧ (∀ x : E, 𝔪 ≠ smoothVanishingIdeal 𝓘(ℝ, E) x) ∧
        IsEmpty ((C^∞⟮𝓘(ℝ, E), E; ℝ⟯ ⧸ 𝔪) →ₐ[ℝ] ℝ) := by
  obtain ⟨𝔪, h𝔪, -, hfree⟩ :=
    exists_isMaximal_compactSupportIdeal_le_and_ne_smoothVanishingIdeal 𝓘(ℝ, E) E
  exact ⟨𝔪, h𝔪, hfree, isEmpty_quotient_algHom_of_forall_ne_smoothVanishingIdeal h𝔪 hfree⟩

/-- Concrete nontrivial witness on `ℝ`: `C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯` admits a free maximal ideal whose
quotient field has no unital `ℝ`-algebra homomorphism to `ℝ`. -/
theorem exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom_real :
    ∃ 𝔪 : Ideal C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯,
      𝔪.IsMaximal ∧ (∀ x : ℝ, 𝔪 ≠ smoothVanishingIdeal 𝓘(ℝ, ℝ) x) ∧
        IsEmpty ((C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ ⧸ 𝔪) →ₐ[ℝ] ℝ) :=
  exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom ℝ

end ModelFreeMaximal

end TauCeti
