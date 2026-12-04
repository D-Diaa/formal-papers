module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Subbundle

import TauCeti.Analysis.Normed.Operator.IdempotentRange
import TauCeti.Topology.VectorBundle.ConstantRank
import TauCeti.Topology.VectorBundle.Section

/-!
# Idempotent Bundle Endomorphisms and Whitney Sum Splittings

Direct-summand decompositions of topological vector bundles $E \to B$ correspond to continuous
idempotent sections $P \in \Gamma(B, \mathrm{Hom}(E, E))$ satisfying $P_x^2 = P_x$ on every fiber
$E_x$. This module develops the fiberwise algebraic and topological splitting of an idempotent
continuous linear endomorphism, local coordinate expressions in preferred bundle trivializations,
Kato-intertwiner local equivalence of ranges and kernels over Banach model fibers, local and global
constancy of finite and cardinal ranks without finite-dimensionality hypotheses, continuous local
subbundle frames over preconnected bases in finite rank, the global total-space Whitney sum
homeomorphism $\mathrm{im}(P) \oplus \ker(P) \simeq E$ without completeness or finite-rank
assumptions, and concrete witnesses on the trivial rank-$2$ real bundle over $\mathbb{R}$.

## Main declarations

- `IsIdempotentElem.ker_eq_range_one_sub`, `IsIdempotentElem.range_eq_ker_one_sub`:
  kernel/range duality $\ker(p) = \mathrm{im}(1 - p)$ and $\mathrm{im}(p) = \ker(1 - p)$ for an
  idempotent continuous linear endomorphism $p \in \mathcal{L}(M, M)$.
- `ContinuousLinearMap.idempotentRangeKerEquiv`: explicit continuous $R$-linear equivalence
  $(\mathrm{im}(p) \times \ker(p)) \simeq_L M$ sending $(u, v)$ to $u + v$ with inverse
  $w \mapsto (p(w), w - p(w))$ for an idempotent $p \in \mathcal{L}(M, M)$.
- `ContinuousLinearMap.isIdempotentElem_inCoordinates_iff`,
  `ContinuousLinearMap.inCoordinates_one_sub`,
  `ContinuousLinearMap.rangeInCoordinatesEquiv`: invariance of idempotence, complementary
  idempotents, and range continuous linear equivalences under `ContinuousLinearMap.inCoordinates`.
- `Bundle.continuous_hom_bundle_id`, `Bundle.continuous_hom_bundle_one_sub`: continuity of the
  identity section and complementary section $x \mapsto 1 - P_x$ in $\mathrm{Hom}(E, E)$.
- `Bundle.eventually_nonempty_continuousLinearEquiv_range`,
  `Bundle.eventually_nonempty_continuousLinearEquiv_ker`,
  `Bundle.isLocallyConstant_finrank_range`, `Bundle.isLocallyConstant_finrank_ker`,
  `Bundle.isLocallyConstant_rank_range`, `Bundle.isLocallyConstant_rank_ker`: local continuous
  linear equivalence of ranges and kernels and local constancy of finite and cardinal ranks for a
  continuous idempotent endomorphism over a Banach model fiber.
- `Bundle.hasLocalSubbundleFrames_range_of_isIdempotentElem`,
  `Bundle.hasLocalSubbundleFrames_ker_of_isIdempotentElem`: continuous local subbundle frames for
  $\mathrm{im}(P)$ and $\ker(P)$ over a preconnected base when $\mathbb{K}$ is complete and $F$ is
  finite-dimensional.
- `Bundle.idempotentSubbundleProdHomeomorph`: total-space Whitney sum homeomorphism
  $\mathrm{im}(P) \oplus \ker(P) \simeq E$ covering $\mathrm{id}_B$ with explicit inverse
  $(x, w) \mapsto (x, (P_x(w), w - P_x(w)))$.
- `Bundle.movingKerIdempotentEnd`, `Bundle.scalingNonIdempotentEnd`,
  `Bundle.rankJumpIdempotentEnd`: concrete moving-kernel idempotent, non-idempotent scaling, and
  discontinuous rank-jumping idempotent families on `Bundle.Trivial ℝ (ℝ × ℝ)`.
-/

@[expose] public section

open Bundle Filter Function Set Topology
open scoped Ring

namespace ContinuousLinearMap

section AlgebraicSplitting

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- The range and kernel of an idempotent continuous linear endomorphism are complementary
submodules. -/
theorem IsIdempotentElem.isCompl {p : M →L[R] M} (hp : IsIdempotentElem p) :
    IsCompl p.range p.ker :=
  (IsIdempotentElem.isTopCompl hp).isCompl

/-- For an idempotent continuous linear endomorphism $p$, every vector $w - p(w)$ lies in
$\ker(p)$. -/
theorem IsIdempotentElem.sub_apply_mem_ker {p : M →L[R] M} (hp : IsIdempotentElem p) (w : M) :
    w - p w ∈ p.ker := by
  have hp2 : p (p w) = p w := by
    simpa only [mul_apply_eq_comp] using congr($hp.eq w)
  rw [LinearMap.mem_ker, coe_coe, map_sub, hp2, sub_self]

variable [IsTopologicalAddGroup M]

/-- For an idempotent continuous linear endomorphism $p$ on a topological additive group $M$, the
kernel of $p$ equals the range of the complementary idempotent $1 - p$ (whose idempotence is
`hp.one_sub`). -/
theorem IsIdempotentElem.ker_eq_range_one_sub {p : M →L[R] M} (hp : IsIdempotentElem p) :
    p.ker = (1 - p).range :=
  LinearMap.IsIdempotentElem.ker_eq_range_one_sub (IsIdempotentElem.toLinearMap hp)

/-- For an idempotent continuous linear endomorphism $p$ on a topological additive group $M$, the
range of $p$ equals the kernel of $1 - p$. -/
theorem IsIdempotentElem.range_eq_ker_one_sub {p : M →L[R] M} (hp : IsIdempotentElem p) :
    p.range = (1 - p).ker :=
  LinearMap.IsIdempotentElem.range_eq_ker_one_sub (IsIdempotentElem.toLinearMap hp)

/-- Explicit continuous $R$-linear equivalence $(\mathrm{im}(p) \times \ker(p)) \simeq_L M$
associated to an idempotent continuous linear endomorphism $p$ on a topological additive group $M$,
sending $(u, v)$ to $u + v$ with inverse $w \mapsto (p(w), w - p(w))$. -/
def idempotentRangeKerEquiv {p : M →L[R] M} (hp : IsIdempotentElem p) :
    (p.range × p.ker) ≃L[R] M :=
  ContinuousLinearEquiv.equivOfInverse
    (p.range.subtypeL.coprod p.ker.subtypeL)
    (p.rangeRestrict.prod ((1 - p).codRestrict p.ker fun w ↦ by
      simpa only [sub_apply, one_apply_eq_self] using IsIdempotentElem.sub_apply_mem_ker hp w))
    (fun ⟨u, v⟩ ↦ by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simp [IsIdempotentElem.apply_coe_range hp u]
      · simp [IsIdempotentElem.apply_coe_range hp u])
    (fun w ↦ by simp [sub_apply])

/-- Forward evaluation of `idempotentRangeKerEquiv`, summing range and kernel. -/
@[simp, grind =]
theorem idempotentRangeKerEquiv_apply {p : M →L[R] M} (hp : IsIdempotentElem p)
    (q : p.range × p.ker) :
    idempotentRangeKerEquiv hp q = (q.1 : M) + (q.2 : M) :=
  rfl

/-- Explicit inverse evaluation of `ContinuousLinearMap.idempotentRangeKerEquiv` at $w \in M$. -/
theorem idempotentRangeKerEquiv_symm_apply {p : M →L[R] M} (hp : IsIdempotentElem p) (w : M) :
    (idempotentRangeKerEquiv hp).symm w =
      (p.rangeRestrict w, ⟨w - p w, IsIdempotentElem.sub_apply_mem_ker hp w⟩) :=
  rfl

/-- Underlying range component `p w` of `(idempotentRangeKerEquiv hp).symm w`. -/
@[simp, grind =]
theorem coe_fst_idempotentRangeKerEquiv_symm {p : M →L[R] M} (hp : IsIdempotentElem p) (w : M) :
    (((idempotentRangeKerEquiv hp).symm w).1 : M) = p w :=
  rfl

/-- Underlying kernel component `w - p w` of `(idempotentRangeKerEquiv hp).symm w`. -/
@[simp, grind =]
theorem coe_snd_idempotentRangeKerEquiv_symm {p : M →L[R] M} (hp : IsIdempotentElem p) (w : M) :
    (((idempotentRangeKerEquiv hp).symm w).2 : M) = w - p w :=
  rfl

end AlgebraicSplitting

section InCoordinates

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over the base set of the preferred trivialization of $E$ at $x_0$, the coordinate expression of
a continuous linear endomorphism $A \in \mathcal{L}(E_x, E_x)$ is idempotent if and only if $A$ is
idempotent. -/
theorem isIdempotentElem_inCoordinates_iff
    {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
    {x₀ x : B} (hx : x ∈ (trivializationAt F E x₀).baseSet) (A : E x →L[𝕜] E x) :
    IsIdempotentElem (inCoordinates F E F E x₀ x x₀ x A) ↔ IsIdempotentElem A := by
  simp only [IsIdempotentElem, mul_def, ← inCoordinates_comp A A hx]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (inCoordinates F E F E x₀ x x₀ x) h⟩
  rw [inCoordinates_eq hx hx, inCoordinates_eq hx hx] at h
  set e := (trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx
  ext v
  have hv := DFunLike.congr_fun h (e v)
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at hv
  exact e.injective hv

variable {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- Over the base set of the preferred trivialization of $E$ at $x_0$, the coordinate expression of
$1 - A$ equals $1$ minus the coordinate expression of $A$. -/
theorem inCoordinates_one_sub [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousConstSMul 𝕜 (E x)] {x₀ x : B}
    (hx : x ∈ (trivializationAt F E x₀).baseSet) (A : E x →L[𝕜] E x) :
    inCoordinates F E F E x₀ x x₀ x (1 - A) = 1 - inCoordinates F E F E x₀ x x₀ x A := by
  rw [inCoordinates_eq_conjContinuousAlgEquiv hx, inCoordinates_eq_conjContinuousAlgEquiv hx,
    map_sub, map_one]

/-- In preferred trivializations whose base sets contain $x$ and $y$, the target trivialization
fiber equivalence restricts to a continuous $\mathbb{K}$-linear equivalence from the range of
$\phi \in \mathcal{L}(E_x, W_y)$ onto the range of its coordinate expression. -/
noncomputable def rangeInCoordinatesEquiv {B' F' : Type*} [TopologicalSpace B']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {W : B' → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)]
    [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W]
    {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) (ϕ : E x →L[𝕜] W y) :
    ϕ.range ≃L[𝕜] (inCoordinates F E F' W x₀ x y₀ y ϕ).range :=
  let e := (trivializationAt F' W y₀).continuousLinearEquivAt 𝕜 y hy
  ContinuousLinearEquiv.equivOfInverse
    (((e : W y →L[𝕜] F').comp ϕ.range.subtypeL).codRestrict _ fun v ↦ by
      rw [mem_range_inCoordinates_iff hx hy,
        ← Trivialization.continuousLinearEquivAt_symm_apply (R := 𝕜) _ _ hy]
      exact (e.symm_apply_apply v.1).symm ▸ v.2)
    (((e.symm : F' →L[𝕜] W y).comp (inCoordinates F E F' W x₀ x y₀ y ϕ).range.subtypeL).codRestrict
      _ fun w ↦ by
        have hw := (mem_range_inCoordinates_iff hx hy w.1).mp w.2
        rwa [← Trivialization.continuousLinearEquivAt_symm_apply (R := 𝕜) _ _ hy] at hw)
    (fun v ↦ Subtype.ext (e.symm_apply_apply v.1))
    (fun w ↦ Subtype.ext (e.apply_symm_apply w.1))

/-- Ambient target coercion of `ContinuousLinearMap.rangeInCoordinatesEquiv` applied to `v`. -/
@[simp, grind =]
theorem coe_rangeInCoordinatesEquiv_apply {B' F' : Type*} [TopologicalSpace B']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {W : B' → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)]
    [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W]
    {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) (ϕ : E x →L[𝕜] W y) (v : ϕ.range) :
    (rangeInCoordinatesEquiv hx hy ϕ v : F') =
      (trivializationAt F' W y₀).continuousLinearEquivAt 𝕜 y hy v :=
  rfl

/-- Ambient fiber coercion of `(rangeInCoordinatesEquiv hx hy ϕ).symm` on `w`. -/
@[simp, grind =]
theorem coe_rangeInCoordinatesEquiv_symm_apply {B' F' : Type*} [TopologicalSpace B']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {W : B' → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)]
    [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W]
    {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) (ϕ : E x →L[𝕜] W y)
    (w : (inCoordinates F E F' W x₀ x y₀ y ϕ).range) :
    ((rangeInCoordinatesEquiv hx hy ϕ).symm w : W y) =
      ((trivializationAt F' W y₀).continuousLinearEquivAt 𝕜 y hy).symm w :=
  rfl

end InCoordinates

end ContinuousLinearMap

namespace Bundle

section HomEnd

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- The fiberwise identity endomorphism $x \mapsto \mathrm{id}_{E_x}$ is a continuous section of
the endomorphism bundle $\mathrm{Hom}(E, E)$. -/
theorem continuous_hom_bundle_id :
    Continuous fun x : B ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (1 : E x →L[𝕜] E x) :=
  TauCeti.continuous_hom_bundle_of_inCoordinates_eq_const fun _ _ hx _ ↦
    ContinuousLinearMap.inCoordinates_id hx

/-- If $P$ is a continuous section of the endomorphism bundle $\mathrm{Hom}(E, E)$, then the
complementary endomorphism family $x \mapsto 1 - P_x$ is also a continuous section of
$\mathrm{Hom}(E, E)$. -/
theorem continuous_hom_bundle_one_sub {P : ∀ x, E x →L[𝕜] E x}
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x)) :
    Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (1 - P x) := by
  have hneg : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (-P x) :=
    continuous_iff_continuousAt.mpr fun x ↦ by
      simpa only [neg_one_smul] using
        (continuousAt_const (y := (-1 : 𝕜))).smul_section (hP.continuousAt (x := x))
  simpa only [sub_eq_add_neg] using continuous_hom_bundle_id.add_section 𝕜 hneg

end HomEnd

section RankAndFrames

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {P : ∀ x, E x →L[𝕜] E x}

section Banach

variable [CompleteSpace F]

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
for every $x_0 \in B$ the ranges $\mathrm{im}(P_{x_0})$ and $\mathrm{im}(P_x)$ are continuously
$\mathbb{K}$-linearly equivalent for all $x$ in a neighborhood of $x_0$. -/
theorem eventually_nonempty_continuousLinearEquiv_range
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x₀ : B) :
    ∀ᶠ x in 𝓝 x₀, Nonempty ((P x₀).range ≃L[𝕜] (P x).range) := by
  let U : Set B := (trivializationAt F E x₀).baseSet
  have hU_open : IsOpen U := (trivializationAt F E x₀).open_baseSet
  have hx₀ : x₀ ∈ U := mem_baseSet_trivializationAt F E x₀
  let q : U → F →L[𝕜] F := fun y ↦
    ContinuousLinearMap.inCoordinates F E F E x₀ y.1 x₀ y.1 (P y.1)
  have hq_cont : Continuous q :=
    continuousOn_iff_continuous_domRestrict.mp
      ((TauCeti.continuousOn_inCoordinates hP x₀).mono fun _ hx ↦ ⟨hx, hx⟩)
  have hq_idem : ∀ y : U, IsIdempotentElem (q y) := fun y ↦
    (ContinuousLinearMap.isIdempotentElem_inCoordinates_iff y.2 (P y.1)).mpr (hP_idem y.1)
  have hev := TauCeti.eventually_nonempty_continuousLinearEquiv_range hq_cont hq_idem ⟨x₀, hx₀⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  filter_upwards [hev, hU_open.mem_nhds hx₀] with x hx hxU
  obtain ⟨e_mid⟩ := hx ⟨x, hxU⟩ rfl
  exact ⟨(ContinuousLinearMap.rangeInCoordinatesEquiv hx₀ hx₀ (P x₀)).trans
    (e_mid.trans (ContinuousLinearMap.rangeInCoordinatesEquiv hxU hxU (P x)).symm)⟩

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
for every $x_0 \in B$ the kernels $\ker(P_{x_0})$ and $\ker(P_x)$ are continuously
$\mathbb{K}$-linearly equivalent for all $x$ in a neighborhood of $x_0$. -/
theorem eventually_nonempty_continuousLinearEquiv_ker
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x₀ : B) :
    ∀ᶠ x in 𝓝 x₀, Nonempty ((P x₀).ker ≃L[𝕜] (P x).ker) := by
  filter_upwards [eventually_nonempty_continuousLinearEquiv_range
    (continuous_hom_bundle_one_sub hP) (fun x ↦ (hP_idem x).one_sub) x₀] with x hx
  rwa [ContinuousLinearMap.IsIdempotentElem.ker_eq_range_one_sub (hP_idem x₀),
    ContinuousLinearMap.IsIdempotentElem.ker_eq_range_one_sub (hP_idem x)]

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
the predicate $x \mapsto \mathrm{Nonempty}(\mathrm{im}(P_{x_0}) \simeq_L \mathrm{im}(P_x))$ is
locally constant on $B$. -/
theorem isLocallyConstant_nonempty_continuousLinearEquiv_range
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x₀ : B) :
    IsLocallyConstant fun x ↦ Nonempty ((P x₀).range ≃L[𝕜] (P x).range) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₁ ↦
    (eventually_nonempty_continuousLinearEquiv_range hP hP_idem x₁).mono fun _ ⟨e⟩ ↦
      propext ⟨fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩, fun ⟨f⟩ ↦ ⟨f.trans e⟩⟩

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
the predicate $x \mapsto \mathrm{Nonempty}(\ker(P_{x_0}) \simeq_L \ker(P_x))$ is locally constant
on $B$. -/
theorem isLocallyConstant_nonempty_continuousLinearEquiv_ker
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x₀ : B) :
    IsLocallyConstant fun x ↦ Nonempty ((P x₀).ker ≃L[𝕜] (P x).ker) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₁ ↦
    (eventually_nonempty_continuousLinearEquiv_ker hP hP_idem x₁).mono fun _ ⟨e⟩ ↦
      propext ⟨fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩, fun ⟨f⟩ ↦ ⟨f.trans e⟩⟩

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
the finite rank $x \mapsto \mathrm{finrank}_{\mathbb{K}}(\mathrm{im}(P_x))$ is locally constant on
$B$ without any finite-dimensionality assumption on $F$. -/
theorem isLocallyConstant_finrank_range
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) :
    IsLocallyConstant fun x ↦ Module.finrank 𝕜 (P x).range :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦
    (eventually_nonempty_continuousLinearEquiv_range hP hP_idem x₀).mono fun _ ⟨e⟩ ↦
      e.toLinearEquiv.finrank_eq.symm

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
the finite nullity $x \mapsto \mathrm{finrank}_{\mathbb{K}}(\ker(P_x))$ is locally constant on $B$
without any finite-dimensionality assumption on $F$. -/
theorem isLocallyConstant_finrank_ker
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) :
    IsLocallyConstant fun x ↦ Module.finrank 𝕜 (P x).ker :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦
    (eventually_nonempty_continuousLinearEquiv_ker hP hP_idem x₀).mono fun _ ⟨e⟩ ↦
      e.toLinearEquiv.finrank_eq.symm

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
the cardinal rank $x \mapsto \mathrm{rk}_{\mathbb{K}}(\mathrm{im}(P_x))$ is locally constant on
$B$. -/
theorem isLocallyConstant_rank_range
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) :
    IsLocallyConstant fun x ↦ Module.rank 𝕜 (P x).range :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦
    (eventually_nonempty_continuousLinearEquiv_range hP hP_idem x₀).mono fun _ ⟨e⟩ ↦
      e.toLinearEquiv.rank_eq.symm

/-- Along a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$,
the cardinal nullity $x \mapsto \mathrm{rk}_{\mathbb{K}}(\ker(P_x))$ is locally constant on $B$. -/
theorem isLocallyConstant_rank_ker
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) :
    IsLocallyConstant fun x ↦ Module.rank 𝕜 (P x).ker :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦
    (eventually_nonempty_continuousLinearEquiv_ker hP hP_idem x₀).mono fun _ ⟨e⟩ ↦
      e.toLinearEquiv.rank_eq.symm

/-- Over a preconnected base $B$, a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with
Banach model fiber $F$ has continuously $\mathbb{K}$-linearly equivalent ranges $\mathrm{im}(P_x)$
and $\mathrm{im}(P_y)$ at all points $x, y \in B$. -/
theorem nonempty_continuousLinearEquiv_range_of_preconnectedSpace [PreconnectedSpace B]
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x y : B) :
    Nonempty ((P x).range ≃L[𝕜] (P y).range) := by
  have h := (isLocallyConstant_nonempty_continuousLinearEquiv_range hP hP_idem x)
    |>.apply_eq_of_preconnectedSpace y x
  exact h.mpr ⟨ContinuousLinearEquiv.refl 𝕜 (P x).range⟩

/-- Over a preconnected base $B$, a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with
Banach model fiber $F$ has continuously $\mathbb{K}$-linearly equivalent kernels $\ker(P_x)$ and
$\ker(P_y)$ at all points $x, y \in B$. -/
theorem nonempty_continuousLinearEquiv_ker_of_preconnectedSpace [PreconnectedSpace B]
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x y : B) :
    Nonempty ((P x).ker ≃L[𝕜] (P y).ker) := by
  have h := (isLocallyConstant_nonempty_continuousLinearEquiv_ker hP hP_idem x)
    |>.apply_eq_of_preconnectedSpace y x
  exact h.mpr ⟨ContinuousLinearEquiv.refl 𝕜 (P x).ker⟩

/-- Over a preconnected base $B$, the finite rank
$x \mapsto \mathrm{finrank}_{\mathbb{K}}(\mathrm{im}(P_x))$
of a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$ is
constant on $B$. -/
theorem finrank_range_eq_of_preconnectedSpace [PreconnectedSpace B]
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x y : B) :
    Module.finrank 𝕜 (P x).range = Module.finrank 𝕜 (P y).range :=
  (isLocallyConstant_finrank_range hP hP_idem).apply_eq_of_preconnectedSpace x y

/-- Over a preconnected base $B$, the finite nullity
$x \mapsto \mathrm{finrank}_{\mathbb{K}}(\ker(P_x))$
of a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$ is
constant on $B$. -/
theorem finrank_ker_eq_of_preconnectedSpace [PreconnectedSpace B]
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x y : B) :
    Module.finrank 𝕜 (P x).ker = Module.finrank 𝕜 (P y).ker :=
  (isLocallyConstant_finrank_ker hP hP_idem).apply_eq_of_preconnectedSpace x y

/-- Over a preconnected base $B$, the cardinal rank
$x \mapsto \mathrm{rk}_{\mathbb{K}}(\mathrm{im}(P_x))$
of a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$ is
constant on $B$. -/
theorem rank_range_eq_of_preconnectedSpace [PreconnectedSpace B]
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x y : B) :
    Module.rank 𝕜 (P x).range = Module.rank 𝕜 (P y).range :=
  (isLocallyConstant_rank_range hP hP_idem).apply_eq_of_preconnectedSpace x y

/-- Over a preconnected base $B$, the cardinal nullity
$x \mapsto \mathrm{rk}_{\mathbb{K}}(\ker(P_x))$
of a continuous idempotent section $P$ of $\mathrm{Hom}(E, E)$ with Banach model fiber $F$ is
constant on $B$. -/
theorem rank_ker_eq_of_preconnectedSpace [PreconnectedSpace B]
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x y : B) :
    Module.rank 𝕜 (P x).ker = Module.rank 𝕜 (P y).ker :=
  (isLocallyConstant_rank_ker hP hP_idem).apply_eq_of_preconnectedSpace x y

end Banach

section FiniteRank

/-- On a topological vector bundle $E \to B$ with finite-dimensional model fiber $F$, the finite
ranks of the range and kernel of any fiber endomorphism sum to
$\mathrm{finrank}_{\mathbb{K}}(F)$. -/
theorem finrank_range_add_finrank_ker_eq_finrank
    {E' : B → Type*} [∀ y, AddCommGroup (E' y)] [∀ y, Module 𝕜 (E' y)]
    [∀ y, TopologicalSpace (E' y)] [TopologicalSpace (TotalSpace F E')]
    [FiberBundle F E'] [VectorBundle 𝕜 F E'] [FiniteDimensional 𝕜 F]
    {x : B} (A : E' x →L[𝕜] E' x) :
    Module.finrank 𝕜 A.range + Module.finrank 𝕜 A.ker = Module.finrank 𝕜 F := by
  have _ : FiniteDimensional 𝕜 (E' x) := VectorBundle.finiteDimensional 𝕜 F E' x
  rw [LinearMap.finrank_range_add_finrank_ker (A : E' x →ₗ[𝕜] E' x),
    VectorBundle.finrank_eq 𝕜 F E' x]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [PreconnectedSpace B]

/-- Over a preconnected base $B$ with base point $x_0 \in B$, if $\mathbb{K}$ is complete and $F$
is finite-dimensional, then the ranges $(\mathrm{im}(P_x))_{x \in B}$ of a continuous idempotent
section $P$ of $\mathrm{Hom}(E, E)$ admit continuous local subbundle frames of size
$\mathrm{finrank}_{\mathbb{K}}(\mathrm{im}(P_{x_0}))$ near every point of $B$ (and therefore form a
vector subbundle of $E$ when $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$ via
`TauCeti.HasLocalSubbundleFrames.vectorBundle`). -/
theorem hasLocalSubbundleFrames_range_of_isIdempotentElem
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x₀ : B) :
    TauCeti.HasLocalSubbundleFrames F (Fin (Module.finrank 𝕜 (P x₀).range))
      fun x ↦ (P x).range := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  exact TauCeti.hasLocalSubbundleFrames_range hP fun x ↦
    finrank_range_eq_of_preconnectedSpace hP hP_idem x x₀

/-- Over a preconnected base $B$ with base point $x_0 \in B$, if $\mathbb{K}$ is complete and $F$
is finite-dimensional, then the kernels $(\ker(P_x))_{x \in B}$ of a continuous idempotent section
$P$ of $\mathrm{Hom}(E, E)$ admit continuous local subbundle frames of size
$\mathrm{finrank}_{\mathbb{K}}(F) - \mathrm{finrank}_{\mathbb{K}}(\mathrm{im}(P_{x_0}))$ near every
point of $B$ (and therefore form a vector subbundle of $E$ when $\mathbb{K}$ is $\mathbb{R}$ or
$\mathbb{C}$ via `TauCeti.HasLocalSubbundleFrames.vectorBundle`). -/
theorem hasLocalSubbundleFrames_ker_of_isIdempotentElem
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) (x₀ : B) :
    TauCeti.HasLocalSubbundleFrames F
      (Fin (Module.finrank 𝕜 F - Module.finrank 𝕜 (P x₀).range))
      fun x ↦ (P x).ker := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  exact TauCeti.hasLocalSubbundleFrames_ker hP fun x ↦
    finrank_range_eq_of_preconnectedSpace hP hP_idem x x₀

end FiniteRank

end RankAndFrames

section WhitneySplitting

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {P : ∀ x, E x →L[𝕜] E x}

/-- **Total-space Whitney sum splitting of an idempotent bundle endomorphism.** Equipping the total
spaces of $(\mathrm{im}(P_x))_{x \in B}$ and $(\ker(P_x))_{x \in B}$ with the subspace topologies
inherited from `TotalSpace F E` (`TauCeti.subbundleTopology`), fiberwise addition defines a
homeomorphism from the direct-sum total space
`TotalSpace (F₁ × F₂) ((fun x ↦ (P x).range) ×ᵇ fun x ↦ (P x).ker)` onto `TotalSpace F E`
covering $\mathrm{id}_B$, with explicit continuous inverse
$(x, w) \mapsto (x, (P_x(w), w - P_x(w)))$. Neither completeness nor finite-dimensionality of $F$
is assumed. -/
def idempotentSubbundleProdHomeomorph (F₁ F₂ : Type*)
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x)) :
    let _ := TauCeti.subbundleTopology F (F' := F₁) fun x ↦ (P x).range
    let _ := TauCeti.subbundleTopology F (F' := F₂) fun x ↦ (P x).ker
    TotalSpace (F₁ × F₂) ((fun x ↦ (P x).range) ×ᵇ fun x ↦ (P x).ker) ≃ₜ TotalSpace F E :=
  let _ := TauCeti.subbundleTopology F (F' := F₁) fun x ↦ (P x).range
  let _ := TauCeti.subbundleTopology F (F' := F₂) fun x ↦ (P x).ker
  { toFun v := ⟨v.proj, (v.2.1 : E v.proj) + (v.2.2 : E v.proj)⟩
    invFun p := ⟨p.proj, (ContinuousLinearMap.idempotentRangeKerEquiv (hP_idem p.proj)).symm p.2⟩
    left_inv := fun ⟨x, q⟩ ↦
      congrArg (TotalSpace.mk x)
        ((ContinuousLinearMap.idempotentRangeKerEquiv (hP_idem x)).symm_apply_apply q)
    right_inv := fun ⟨x, w⟩ ↦
      congrArg (TotalSpace.mk x)
        ((ContinuousLinearMap.idempotentRangeKerEquiv (hP_idem x)).apply_symm_apply w)
    continuous_toFun := by
      have hD := (FiberBundle.Prod.isInducing_diag F₁ (fun x ↦ (P x).range) F₂
        fun x ↦ (P x).ker).continuous
      have hι₁ : Continuous (fun v : TotalSpace (F₁ × F₂)
          ((fun x ↦ (P x).range) ×ᵇ fun x ↦ (P x).ker) ↦
          (⟨v.proj, (v.2.1 : E v.proj)⟩ : TotalSpace F E)) :=
        (TauCeti.isEmbedding_totalSpace_subbundle F F₁ fun x ↦ (P x).range).continuous.comp
          (continuous_fst.comp hD)
      have hι₂ : Continuous (fun v : TotalSpace (F₁ × F₂)
          ((fun x ↦ (P x).range) ×ᵇ fun x ↦ (P x).ker) ↦
          (⟨v.proj, (v.2.2 : E v.proj)⟩ : TotalSpace F E)) :=
        (TauCeti.isEmbedding_totalSpace_subbundle F F₂ fun x ↦ (P x).ker).continuous.comp
          (continuous_snd.comp hD)
      refine continuous_iff_continuousAt.mpr fun v₀ ↦ ?_
      rw [FiberBundle.continuousAt_totalSpace]
      have h₁ := (FiberBundle.continuousAt_totalSpace F _).mp (hι₁.continuousAt (x := v₀))
      have h₂ := (FiberBundle.continuousAt_totalSpace F _).mp (hι₂.continuousAt (x := v₀))
      set e := trivializationAt F E v₀.proj
      have hx₀ : v₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E v₀.proj
      refine ⟨h₁.1, (h₁.2.add h₂.2).congr ?_⟩
      filter_upwards [h₁.1.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with v hv
      exact ((e.linear 𝕜 hv).map_add (v.2.1 : E v.proj) (v.2.2 : E v.proj)).symm
    continuous_invFun := by
      refine (FiberBundle.Prod.isInducing_diag F₁ (fun x ↦ (P x).range) F₂
        fun x ↦ (P x).ker).continuous_iff.mpr (Continuous.prodMk ?_ ?_)
      · exact (TauCeti.isEmbedding_totalSpace_subbundle F F₁
          fun x ↦ (P x).range).continuous_iff.mpr
          ((hP.comp (FiberBundle.continuous_proj F E)).clm_bundle_apply continuous_id)
      · exact (TauCeti.isEmbedding_totalSpace_subbundle F F₂
          fun x ↦ (P x).ker).continuous_iff.mpr
          (((continuous_hom_bundle_one_sub hP).comp
            (FiberBundle.continuous_proj F E)).clm_bundle_apply continuous_id) }

/-- Forward evaluation of `Bundle.idempotentSubbundleProdHomeomorph`, adding fiber components. -/
@[simp]
theorem idempotentSubbundleProdHomeomorph_apply (F₁ F₂ : Type*)
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x))
    (v : TotalSpace (F₁ × F₂) ((fun x ↦ (P x).range) ×ᵇ fun x ↦ (P x).ker)) :
    let _ := TauCeti.subbundleTopology F (F' := F₁) fun x ↦ (P x).range
    let _ := TauCeti.subbundleTopology F (F' := F₂) fun x ↦ (P x).ker
    idempotentSubbundleProdHomeomorph F₁ F₂ hP hP_idem v =
      ⟨v.proj, (v.2.1 : E v.proj) + (v.2.2 : E v.proj)⟩ :=
  rfl

/-- Inverse evaluation of `Bundle.idempotentSubbundleProdHomeomorph` via `P p.proj`. -/
@[simp]
theorem idempotentSubbundleProdHomeomorph_symm_apply (F₁ F₂ : Type*)
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x))
    (p : TotalSpace F E) :
    let _ := TauCeti.subbundleTopology F (F' := F₁) fun x ↦ (P x).range
    let _ := TauCeti.subbundleTopology F (F' := F₂) fun x ↦ (P x).ker
    (idempotentSubbundleProdHomeomorph F₁ F₂ hP hP_idem).symm p =
      ⟨p.proj, ((P p.proj).rangeRestrict p.2,
        ⟨p.2 - P p.proj p.2,
          ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker (hP_idem p.proj) p.2⟩)⟩ :=
  rfl

/-- The Whitney sum homeomorphism `Bundle.idempotentSubbundleProdHomeomorph` covers $\mathrm{id}_B$
on base projections. -/
theorem proj_idempotentSubbundleProdHomeomorph (F₁ F₂ : Type*)
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x))
    (v : TotalSpace (F₁ × F₂) ((fun x ↦ (P x).range) ×ᵇ fun x ↦ (P x).ker)) :
    let _ := TauCeti.subbundleTopology F (F' := F₁) fun x ↦ (P x).range
    let _ := TauCeti.subbundleTopology F (F' := F₂) fun x ↦ (P x).ker
    (idempotentSubbundleProdHomeomorph F₁ F₂ hP hP_idem v).proj = v.proj :=
  rfl

/-- The inverse Whitney sum homeomorphism `(Bundle.idempotentSubbundleProdHomeomorph ...).symm`
covers $\mathrm{id}_B$ on base projections. -/
theorem proj_idempotentSubbundleProdHomeomorph_symm (F₁ F₂ : Type*)
    (hP : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x (P x))
    (hP_idem : ∀ x, IsIdempotentElem (P x))
    (p : TotalSpace F E) :
    let _ := TauCeti.subbundleTopology F (F' := F₁) fun x ↦ (P x).range
    let _ := TauCeti.subbundleTopology F (F' := F₂) fun x ↦ (P x).ker
    ((idempotentSubbundleProdHomeomorph F₁ F₂ hP hP_idem).symm p).proj = p.proj :=
  rfl

end WhitneySplitting

section Witnesses

/-- Concrete continuous idempotent bundle endomorphism $P_x(a, b) = (a + x b, 0)$ on the trivial
rank-$2$ real bundle `Bundle.Trivial ℝ (ℝ × ℝ)` over $\mathbb{R}$, with constant range
$\mathbb{R} \times \{0\}$ of rank $1$ and genuinely moving kernel
$\ker(P_x) = \{(-x b, b) \mid b \in \mathbb{R}\}$. -/
def movingKerIdempotentEnd (x : ℝ) :
    Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] Bundle.Trivial ℝ (ℝ × ℝ) x :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

/-- Definitional unfolding of `Bundle.movingKerIdempotentEnd`. -/
theorem movingKerIdempotentEnd_def (x : ℝ) :
    movingKerIdempotentEnd x =
      (ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 :=
  rfl

/-- Pointwise evaluation of `Bundle.movingKerIdempotentEnd x` on `v : ℝ × ℝ`. -/
@[simp, grind =]
theorem movingKerIdempotentEnd_apply (x : ℝ) (v : ℝ × ℝ) :
    movingKerIdempotentEnd x v = (v.1 + x * v.2, 0) :=
  rfl

/-- The family `Bundle.movingKerIdempotentEnd` is continuous as a global section of the
endomorphism bundle
$\mathrm{Hom}(\mathbb{R} \times \mathbb{R}^2, \mathbb{R} \times \mathbb{R}^2)$. -/
theorem continuous_hom_bundle_movingKerIdempotentEnd :
    Continuous fun x : ℝ ↦
      TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        (E := fun x ↦ Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] Bundle.Trivial ℝ (ℝ × ℝ) x)
        x (movingKerIdempotentEnd x) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, continuousAt_clm_apply.mpr fun v ↦ ?_⟩
  have hc : ContinuousAt (fun x : ℝ ↦ (v.1 + x * v.2, (0 : ℝ))) x₀ :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).prodMk continuousAt_const
  refine hc.congr (.of_forall fun x ↦ ?_)
  dsimp only [TotalSpace.mk']
  rw [ContinuousLinearMap.inCoordinates_eq (by simp) (by simp)]
  simp

/-- Every operator `Bundle.movingKerIdempotentEnd x` is idempotent. -/
theorem isIdempotentElem_movingKerIdempotentEnd (x : ℝ) :
    IsIdempotentElem (movingKerIdempotentEnd x) := by
  ext <;> simp

/-- For every $x \in \mathbb{R}$, the range of `Bundle.movingKerIdempotentEnd x` is the horizontal
axis $\mathbb{R} \times \{0\}$. -/
theorem range_movingKerIdempotentEnd (x : ℝ) :
    (movingKerIdempotentEnd x).range = LinearMap.range (LinearMap.inl ℝ ℝ ℝ) := by
  ext ⟨a, b⟩
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, movingKerIdempotentEnd_apply,
    LinearMap.inl_apply, Prod.mk.injEq]
  exact ⟨fun ⟨⟨u, v⟩, huv, hb⟩ ↦ ⟨u + x * v, huv, hb⟩,
    fun ⟨u, hu, hb⟩ ↦ ⟨(u, 0), by simp [hu], hb⟩⟩

/-- For every $x \in \mathbb{R}$, `Bundle.movingKerIdempotentEnd x` has range of finite rank $1$. -/
theorem finrank_range_movingKerIdempotentEnd (x : ℝ) :
    Module.finrank ℝ (movingKerIdempotentEnd x).range = 1 := by
  rw [range_movingKerIdempotentEnd, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
    Module.finrank_self]

/-- For every $x \in \mathbb{R}$, the range of `Bundle.movingKerIdempotentEnd x` is nontrivial. -/
theorem nontrivial_range_movingKerIdempotentEnd (x : ℝ) :
    Nontrivial (movingKerIdempotentEnd x).range :=
  ⟨⟨(1, 0), (1, 0), by simp⟩, 0, fun h ↦ one_ne_zero (congrArg (fun v ↦ v.1.1) h)⟩

/-- Characterization of the moving kernel $\ker(P_x) = \{(a, b) \in \mathbb{R}^2 \mid a + x b = 0\}$
of `Bundle.movingKerIdempotentEnd`. -/
@[grind =]
theorem mem_ker_movingKerIdempotentEnd_iff (x : ℝ) (v : ℝ × ℝ) :
    v ∈ (movingKerIdempotentEnd x).ker ↔ v.1 + x * v.2 = 0 := by
  simp [LinearMap.mem_ker]

/-- For every $x \in \mathbb{R}$, the kernel of `Bundle.movingKerIdempotentEnd x` is nontrivial. -/
theorem nontrivial_ker_movingKerIdempotentEnd (x : ℝ) :
    Nontrivial (movingKerIdempotentEnd x).ker :=
  ⟨⟨(-x, 1), (mem_ker_movingKerIdempotentEnd_iff x (-x, 1)).mpr (by ring)⟩, 0, by simp⟩

/-- The kernels of `Bundle.movingKerIdempotentEnd` at $0$ and $1$ are distinct subspaces of
$\mathbb{R} \times \mathbb{R}$. -/
theorem ker_movingKerIdempotentEnd_zero_ne_one :
    (movingKerIdempotentEnd 0).ker ≠ (movingKerIdempotentEnd 1).ker := by
  intro h
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ (movingKerIdempotentEnd 0).ker := by simp
  rw [h] at hmem
  norm_num [mem_ker_movingKerIdempotentEnd_iff] at hmem

/-- Concrete continuous non-idempotent bundle endomorphism $Q_x(a, b) = (2 a, 0)$ on
`Bundle.Trivial ℝ (ℝ × ℝ)`. -/
def scalingNonIdempotentEnd (x : ℝ) :
    Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] Bundle.Trivial ℝ (ℝ × ℝ) x :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

/-- Definitional unfolding of `Bundle.scalingNonIdempotentEnd`. -/
theorem scalingNonIdempotentEnd_def (x : ℝ) :
    scalingNonIdempotentEnd x =
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0 :=
  rfl

/-- Pointwise evaluation of `Bundle.scalingNonIdempotentEnd x` on `v : ℝ × ℝ`. -/
@[simp, grind =]
theorem scalingNonIdempotentEnd_apply (x : ℝ) (v : ℝ × ℝ) :
    scalingNonIdempotentEnd x v = (2 * v.1, 0) :=
  rfl

/-- The scaling family `Bundle.scalingNonIdempotentEnd` is continuous as a section of
$\mathrm{Hom}(\mathbb{R} \times \mathbb{R}^2, \mathbb{R} \times \mathbb{R}^2)$. -/
theorem continuous_hom_bundle_scalingNonIdempotentEnd :
    Continuous fun x : ℝ ↦
      TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        (E := fun x ↦ Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] Bundle.Trivial ℝ (ℝ × ℝ) x)
        x (scalingNonIdempotentEnd x) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, continuousAt_clm_apply.mpr fun v ↦ ?_⟩
  refine (continuousAt_const (y := (2 * v.1, (0 : ℝ)))).congr (.of_forall fun x ↦ ?_)
  dsimp only [TotalSpace.mk']
  rw [ContinuousLinearMap.inCoordinates_eq (by simp) (by simp)]
  simp

/-- At every base point $x \in \mathbb{R}$, `Bundle.scalingNonIdempotentEnd x` is not idempotent. -/
theorem not_isIdempotentElem_scalingNonIdempotentEnd (x : ℝ) :
    ¬ IsIdempotentElem (scalingNonIdempotentEnd x) := by
  intro h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h.eq (1, 0))
  norm_num [mul_apply_eq_comp] at h1

/-- In particular, `Bundle.scalingNonIdempotentEnd 0` is not idempotent ($Q_0^2 \neq Q_0$). -/
theorem not_isIdempotentElem_scalingNonIdempotentEnd_zero :
    ¬ IsIdempotentElem (scalingNonIdempotentEnd 0) :=
  not_isIdempotentElem_scalingNonIdempotentEnd 0

/-- Discontinuous rank-jumping idempotent endomorphism family on `Bundle.Trivial ℝ (ℝ × ℝ)` equal
to $0$ at $x = 0$ and $\mathrm{id}_{\mathbb{R}^2}$ for $x \neq 0$, witnessing the necessity of
section continuity in `Bundle.isLocallyConstant_finrank_range`. -/
noncomputable def rankJumpIdempotentEnd (x : ℝ) :
    Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] Bundle.Trivial ℝ (ℝ × ℝ) x :=
  @ite _ (x = 0) (Classical.dec (x = 0)) 0 (ContinuousLinearMap.id ℝ (ℝ × ℝ))

/-- Definitional unfolding of `Bundle.rankJumpIdempotentEnd`. -/
theorem rankJumpIdempotentEnd_def (x : ℝ) :
    rankJumpIdempotentEnd x =
      @ite _ (x = 0) (Classical.dec (x = 0)) 0 (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
  rfl

/-- At `0`, `Bundle.rankJumpIdempotentEnd` is the zero continuous linear endomorphism. -/
@[simp, grind =]
theorem rankJumpIdempotentEnd_zero : rankJumpIdempotentEnd 0 = 0 := by
  simp [rankJumpIdempotentEnd]

/-- Away from $0$, `Bundle.rankJumpIdempotentEnd x` is the identity operator on
$\mathbb{R} \times \mathbb{R}$. -/
theorem rankJumpIdempotentEnd_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    rankJumpIdempotentEnd x = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  simp [rankJumpIdempotentEnd, hx]

/-- Every operator `Bundle.rankJumpIdempotentEnd x` is idempotent. -/
theorem isIdempotentElem_rankJumpIdempotentEnd (x : ℝ) :
    IsIdempotentElem (rankJumpIdempotentEnd x) := by
  by_cases hx : x = 0
  · subst hx
    simpa only [rankJumpIdempotentEnd_zero] using IsIdempotentElem.zero
  · rw [rankJumpIdempotentEnd_of_ne_zero hx]
    exact IsIdempotentElem.one

/-- At $x = 0$, the range of `Bundle.rankJumpIdempotentEnd 0` has finite rank $0$. -/
@[grind =]
theorem finrank_range_rankJumpIdempotentEnd_zero :
    Module.finrank ℝ (rankJumpIdempotentEnd 0).range = 0 := by
  simp

/-- For $x \neq 0$, the range of `Bundle.rankJumpIdempotentEnd x` has finite rank $2$. -/
theorem finrank_range_rankJumpIdempotentEnd_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Module.finrank ℝ (rankJumpIdempotentEnd x).range = 2 := by
  rw [rankJumpIdempotentEnd_of_ne_zero hx, ContinuousLinearMap.coe_id,
    LinearMap.range_id, finrank_top, Module.finrank_prod, Module.finrank_self]

/-- The range-rank function $x \mapsto \mathrm{finrank}_{\mathbb{R}}(\mathrm{im}(R_x))$ of
`Bundle.rankJumpIdempotentEnd` is not locally constant on $\mathbb{R}$. -/
theorem not_isLocallyConstant_finrank_range_rankJumpIdempotentEnd :
    ¬ IsLocallyConstant fun x ↦ Module.finrank ℝ (rankJumpIdempotentEnd x).range := by
  intro h
  have h01 := h.apply_eq_of_preconnectedSpace (0 : ℝ) 1
  rw [finrank_range_rankJumpIdempotentEnd_zero,
    finrank_range_rankJumpIdempotentEnd_of_ne_zero one_ne_zero] at h01
  omega

/-- Consequently, `Bundle.rankJumpIdempotentEnd` is not continuous as a section of
$\mathrm{Hom}(\mathbb{R} \times \mathbb{R}^2, \mathbb{R} \times \mathbb{R}^2)$. -/
theorem not_continuous_hom_bundle_rankJumpIdempotentEnd :
    ¬ Continuous fun x : ℝ ↦
      TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        (E := fun x ↦ Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] Bundle.Trivial ℝ (ℝ × ℝ) x)
        x (rankJumpIdempotentEnd x) :=
  fun hcont ↦ not_isLocallyConstant_finrank_range_rankJumpIdempotentEnd
    (isLocallyConstant_finrank_range hcont isIdempotentElem_rankJumpIdempotentEnd)

end Witnesses

end Bundle
