module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Untilt Uniformizer Charts and Loop-Group Grassmannian Quotients

In mixed-characteristic local geometry, choosing a uniformizer $\xi$ of Fontaine's integral de Rham
period ring $B_{\mathrm{dR}}^+$ identifies $(B_{\mathrm{dR}}^+, B_{\mathrm{dR}})$ compatibly with
formal power and Laurent series $(C^\sharp[[\xi]], C^\sharp((\xi)))$ over an untilt $C^\sharp$,
thereby identifying the de Rham coset space
$\mathrm{GL}_n(B_{\mathrm{dR}}) / \mathrm{im}(\mathrm{GL}_n(i_{\mathrm{dR}}))$ with the algebraic
$\mathrm{GL}_n$ loop-group affine Grassmannian over $C^\sharp$.

Building on `TauCeti.QuotientGroup.congrOfMapEq` (`TauCeti.Algebra.Group.Subgroup.Map`) for
left-coset transport along group isomorphisms without normality hypotheses, this module establishes:
1. The algebraic loop group `PaperLib.AlgebraicGeometry.Shtuka.LoopGL`, algebraic arc subgroup
   `PaperLib.AlgebraicGeometry.Shtuka.arcGL`, algebraic $\mathrm{GL}_n$ affine Grassmannian coset
   space `PaperLib.AlgebraicGeometry.Shtuka.AlgGrGL` (including nontriviality when $n$ is nonempty
   and the base ring is nontrivial), and ring-isomorphism-induced loop-quotient bijections
   `PaperLib.AlgebraicGeometry.Shtuka.loopQuotientEquivOfRingEquiv`.
2. Untilt uniformizer charts `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart`, the
   compatibility mixin `PaperLib.AlgebraicGeometry.Shtuka.IsCompatibleChart`, the canonical formal
   Laurent chart `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart.canonical`, induced
   loop-quotient and equivariant fixed-point bijections (`loopQuotientEquiv`,
   `loopQuotientFixedPointsEquiv`), and nontrivial positive and negative compatibility witnesses
   over $\mathbb{Q}$ and $\mathbb{Q} \times \mathbb{Q}$.

## Main declarations

* `PaperLib.AlgebraicGeometry.Shtuka.LoopGL`, `PaperLib.AlgebraicGeometry.Shtuka.arcGL`,
  `PaperLib.AlgebraicGeometry.Shtuka.AlgGrGL`,
  `PaperLib.AlgebraicGeometry.Shtuka.instNontrivialAlgGrGL`: algebraic loop group
  $\mathrm{GL}_n(R((t)))$, arc subgroup $\mathrm{L}^+\mathrm{GL}_n(R)$, and affine Grassmannian
  coset space $\mathrm{Gr}_{\mathrm{GL}_n}^{\mathrm{alg}}(R)$.
* `PaperLib.AlgebraicGeometry.Shtuka.map_range_inclBdR_eq_arcGL`,
  `PaperLib.AlgebraicGeometry.Shtuka.loopQuotientEquivOfRingEquiv`: compatibility of
  $\mathrm{GL}_n$ arc subgroups and induced left-coset equivalence from compatible ring
  isomorphisms.
* `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart`,
  `PaperLib.AlgebraicGeometry.Shtuka.IsCompatibleChart`,
  `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart.canonical`,
  `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart.instIsCompatibleChartCanonical`:
  untilt uniformizer charts, ring-homomorphism compatibility mixin, and canonical formal Laurent
  chart.
* `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart.loopQuotientEquiv`,
  `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart.loopQuotientFixedPointsEquiv`:
  chart-induced bijections on $\mathrm{GL}_n$ loop quotients and equivariant fixed-point loci.
* `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart.exists_isCompatibleChart`,
  `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart.exists_not_isCompatibleChart`:
  nontrivial positive and negative witnesses for
  `PaperLib.AlgebraicGeometry.Shtuka.IsCompatibleChart`.
-/

public section

namespace PaperLib.AlgebraicGeometry.Shtuka

section LoopGrassmannian

/-- Algebraic loop group $\mathrm{L}\mathrm{GL}_n(R) = \mathrm{GL}_n(R((t)))$ over a commutative
ring $R$. -/
abbrev LoopGL (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R] : Type _ :=
  Matrix.GeneralLinearGroup n (LaurentSeries R)

/-- Algebraic arc subgroup
$\mathrm{L}^+\mathrm{GL}_n(R) = \mathrm{im}(\mathrm{GL}_n(R[[t]]) \to \mathrm{GL}_n(R((t))))$
inside `PaperLib.AlgebraicGeometry.Shtuka.LoopGL`. -/
noncomputable def arcGL (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R] :
    Subgroup (LoopGL n R) :=
  (Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R))).range

/-- Explicit formula for `PaperLib.AlgebraicGeometry.Shtuka.arcGL` as the range of
`Matrix.GeneralLinearGroup.map` along the canonical power-series inclusion. -/
theorem arcGL_def (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R] :
    arcGL n R =
      (Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R))).range := by
  exact Eq.refl (arcGL n R)

/-- Membership characterization for `PaperLib.AlgebraicGeometry.Shtuka.arcGL`: an element of
$\mathrm{GL}_n(R((t)))$ lies in the arc subgroup if and only if it lifts to
$\mathrm{GL}_n(R[[t]])$. -/
@[grind =]
theorem mem_arcGL_iff {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]
    {g : LoopGL n R} :
    g ∈ arcGL n R ↔
      ∃ g₀ : Matrix.GeneralLinearGroup n (PowerSeries R),
        Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R)) g₀ = g := by
  exact Iff.refl (g ∈ arcGL n R)

/-- Algebraic $\mathrm{GL}_n$ affine Grassmannian coset space
$\mathrm{Gr}_{\mathrm{GL}_n}^{\mathrm{alg}}(R) =
\mathrm{L}\mathrm{GL}_n(R) / \mathrm{L}^+\mathrm{GL}_n(R)$. -/
abbrev AlgGrGL (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R] : Type _ :=
  LoopGL n R ⧸ arcGL n R

/-- Over any nontrivial commutative ring $R$ and nonempty finite rank index type $n$, the algebraic
$\mathrm{GL}_n$ affine Grassmannian $\mathrm{Gr}_{\mathrm{GL}_n}^{\mathrm{alg}}(R)$ is nontrivial,
witnessed by the scalar Laurent matrix $t^{-1} \cdot I_n$ having a pole at degree $-1$. -/
instance instNontrivialAlgGrGL {n : Type*} [DecidableEq n] [Fintype n] [Nonempty n]
    {R : Type*} [CommRing R] [Nontrivial R] : Nontrivial (AlgGrGL n R) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let uInv : (LaurentSeries R)ˣ :=
    { val := HahnSeries.single (-1 : ℤ) (1 : R)
      inv := HahnSeries.single (1 : ℤ) (1 : R)
      val_inv := by simp
      inv_val := by simp }
  refine ⟨((Matrix.GeneralLinearGroup.scalar n uInv : LoopGL n R) : AlgGrGL n R),
    ((1 : LoopGL n R) : AlgGrGL n R), fun hEq ↦ ?_⟩
  have hMem : (Matrix.GeneralLinearGroup.scalar n uInv)⁻¹ * 1 ∈ arcGL n R :=
    QuotientGroup.eq.mp hEq
  have hInvMem : Matrix.GeneralLinearGroup.scalar n uInv ∈ arcGL n R := by
    simpa using inv_mem hMem
  obtain ⟨g₀, hg₀⟩ := mem_arcGL_iff.mp hInvMem
  have hEntry : (Matrix.GeneralLinearGroup.map
      (algebraMap (PowerSeries R) (LaurentSeries R)) g₀) i₀ i₀ =
      (Matrix.GeneralLinearGroup.scalar n uInv : LoopGL n R) i₀ i₀ :=
    (Matrix.GeneralLinearGroup.ext_iff _ _).mp hg₀ i₀ i₀
  have hCoeff := congrArg (fun f : LaurentSeries R ↦ f.coeff (-1)) hEntry
  have hLhs : (algebraMap (PowerSeries R) (LaurentSeries R) (g₀ i₀ i₀)).coeff (-1) = 0 := by
    change (HahnSeries.ofPowerSeries ℤ R (g₀ i₀ i₀)).coeff (-1) = 0
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩
    rw [Nat.castOrderEmbedding_apply] at hk
    omega
  have hRhs : ((Matrix.GeneralLinearGroup.scalar n uInv : LoopGL n R) i₀ i₀).coeff (-1) = 1 := by
    simp [uInv]
  exact zero_ne_one (hLhs.symm.trans (hCoeff.trans hRhs))

/-- Compatible ring isomorphisms $\phi : B_{\mathrm{dR}} \simeq C^\sharp((\xi))$ and
$\phi^+ : B_{\mathrm{dR}}^+ \simeq C^\sharp[[\xi]]$ carry the image of
$\mathrm{GL}_n(i_{\mathrm{dR}})$ onto the algebraic arc subgroup `arcGL n Csharp`. -/
theorem map_range_inclBdR_eq_arcGL (n : Type*) [DecidableEq n] [Fintype n]
    {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]
    (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp)
    (hComm : (algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)).comp powerEquiv.toRingHom =
      laurentEquiv.toRingHom.comp inclBdR) :
    ((Matrix.GeneralLinearGroup.map inclBdR).range).map
      ((Matrix.GeneralLinearGroup.mapEquiv n laurentEquiv :
        Matrix.GeneralLinearGroup n BdR →* LoopGL n Csharp)) = arcGL n Csharp := by
  have hTop : (Matrix.GeneralLinearGroup.map powerEquiv.toRingHom :
      Matrix.GeneralLinearGroup n BdRPlus →*
        Matrix.GeneralLinearGroup n (PowerSeries Csharp)).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (Matrix.GeneralLinearGroup.mapEquiv n powerEquiv).surjective
  change ((Matrix.GeneralLinearGroup.map inclBdR).range).map
    (Matrix.GeneralLinearGroup.map laurentEquiv.toRingHom) = arcGL n Csharp
  rw [MonoidHom.map_range, ← Matrix.GeneralLinearGroup.map_comp, ← hComm,
    Matrix.GeneralLinearGroup.map_comp, ← MonoidHom.map_range, hTop, Subgroup.map_top, arcGL_def]

/-- Canonical bijection of left coset spaces
$\mathrm{GL}_n(B_{\mathrm{dR}}) / \mathrm{im}(\mathrm{GL}_n(i_{\mathrm{dR}})) \simeq
\mathrm{Gr}_{\mathrm{GL}_n}^{\mathrm{alg}}(C^\sharp)$ induced by compatible ring isomorphisms
$\phi : B_{\mathrm{dR}} \simeq C^\sharp((\xi))$ and
$\phi^+ : B_{\mathrm{dR}}^+ \simeq C^\sharp[[\xi]]$. -/
noncomputable def loopQuotientEquivOfRingEquiv (n : Type*) [DecidableEq n] [Fintype n]
    {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]
    (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp)
    (hComm : (algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)).comp powerEquiv.toRingHom =
      laurentEquiv.toRingHom.comp inclBdR) :
    (Matrix.GeneralLinearGroup n BdR ⧸
      (Matrix.GeneralLinearGroup.map inclBdR).range) ≃ AlgGrGL n Csharp :=
  TauCeti.QuotientGroup.congrOfMapEq
    (Matrix.GeneralLinearGroup.mapEquiv n laurentEquiv)
    (map_range_inclBdR_eq_arcGL n inclBdR laurentEquiv powerEquiv hComm)

/-- Explicit formula for `PaperLib.AlgebraicGeometry.Shtuka.loopQuotientEquivOfRingEquiv` in
terms of `TauCeti.QuotientGroup.congrOfMapEq`. -/
theorem loopQuotientEquivOfRingEquiv_def (n : Type*) [DecidableEq n] [Fintype n]
    {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]
    (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp)
    (hComm : (algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)).comp powerEquiv.toRingHom =
      laurentEquiv.toRingHom.comp inclBdR) :
    loopQuotientEquivOfRingEquiv n inclBdR laurentEquiv powerEquiv hComm =
      TauCeti.QuotientGroup.congrOfMapEq
        (Matrix.GeneralLinearGroup.mapEquiv n laurentEquiv)
        (map_range_inclBdR_eq_arcGL n inclBdR laurentEquiv powerEquiv hComm) := by
  rfl

/-- Forward coset evaluation of `PaperLib.AlgebraicGeometry.Shtuka.loopQuotientEquivOfRingEquiv`. -/
@[simp, grind =]
theorem loopQuotientEquivOfRingEquiv_mk (n : Type*) [DecidableEq n] [Fintype n]
    {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]
    (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp)
    (hComm : (algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)).comp powerEquiv.toRingHom =
      laurentEquiv.toRingHom.comp inclBdR) (g : Matrix.GeneralLinearGroup n BdR) :
    loopQuotientEquivOfRingEquiv n inclBdR laurentEquiv powerEquiv hComm (QuotientGroup.mk g) =
      QuotientGroup.mk (Matrix.GeneralLinearGroup.map (laurentEquiv : BdR →+* _) g) := by
  exact TauCeti.QuotientGroup.congrOfMapEq_mk _ _ g

/-- Inverse coset evaluation of `PaperLib.AlgebraicGeometry.Shtuka.loopQuotientEquivOfRingEquiv`. -/
@[simp, grind =]
theorem loopQuotientEquivOfRingEquiv_symm_mk (n : Type*) [DecidableEq n] [Fintype n]
    {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]
    (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp)
    (hComm : (algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)).comp powerEquiv.toRingHom =
      laurentEquiv.toRingHom.comp inclBdR) (g' : LoopGL n Csharp) :
    (loopQuotientEquivOfRingEquiv n inclBdR laurentEquiv powerEquiv hComm).symm
        (QuotientGroup.mk g') =
      QuotientGroup.mk (Matrix.GeneralLinearGroup.map (laurentEquiv.symm : _ →+* BdR) g') := by
  apply (loopQuotientEquivOfRingEquiv n inclBdR laurentEquiv powerEquiv hComm).injective
  rw [Equiv.apply_symm_apply, loopQuotientEquivOfRingEquiv_mk]
  exact congrArg QuotientGroup.mk
    ((Matrix.GeneralLinearGroup.mapEquiv n laurentEquiv).apply_symm_apply g').symm

end LoopGrassmannian

section UntiltCharts

/-- Untilt uniformizer chart packaging a de Rham ring homomorphism
$i_{\mathrm{dR}} : B_{\mathrm{dR}}^+ \to B_{\mathrm{dR}}$ together with ring isomorphisms
$\phi : B_{\mathrm{dR}} \simeq C^\sharp((\xi))$ and
$\phi^+ : B_{\mathrm{dR}}^+ \simeq C^\sharp[[\xi]]$. -/
@[ext]
structure UntiltUniformizerChart (BdR BdRPlus Csharp : Type*)
    [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp] where
  /-- Ring homomorphism $i_{\mathrm{dR}} : B_{\mathrm{dR}}^+ \to B_{\mathrm{dR}}$ embedding the
  integral period ring into $B_{\mathrm{dR}}$. -/
  inclBdR : BdRPlus →+* BdR
  /-- Ring equivalence $\phi : B_{\mathrm{dR}} \simeq C^\sharp((\xi))$ with formal Laurent series
  over $C^\sharp$. -/
  laurentEquiv : BdR ≃+* LaurentSeries Csharp
  /-- Ring equivalence $\phi^+ : B_{\mathrm{dR}}^+ \simeq C^\sharp[[\xi]]$ with formal power series
  over $C^\sharp$. -/
  powerEquiv : BdRPlus ≃+* PowerSeries Csharp

/-- Compatibility condition on a `PaperLib.AlgebraicGeometry.Shtuka.UntiltUniformizerChart`: the
canonical formal power-series embedding $\iota_{C^\sharp} : C^\sharp[[\xi]] \to C^\sharp((\xi))$
commutes with `U.inclBdR` under `U.powerEquiv` and `U.laurentEquiv`. -/
class IsCompatibleChart {BdR BdRPlus Csharp : Type*}
    [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]
    (U : UntiltUniformizerChart BdR BdRPlus Csharp) : Prop where
  /-- Commutativity $\iota_{C^\sharp} \circ \phi^+ = \phi \circ i_{\mathrm{dR}}$. -/
  comp_eq :
    (algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)).comp U.powerEquiv.toRingHom =
      U.laurentEquiv.toRingHom.comp U.inclBdR

section IsCompatibleChartAPI

variable {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]

/-- Characterization of `PaperLib.AlgebraicGeometry.Shtuka.IsCompatibleChart` as equality of
composite ring homomorphisms from `BdRPlus` to `LaurentSeries Csharp`. -/
@[grind =]
theorem isCompatibleChart_iff (U : UntiltUniformizerChart BdR BdRPlus Csharp) :
    IsCompatibleChart U ↔
      (algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)).comp U.powerEquiv.toRingHom =
        U.laurentEquiv.toRingHom.comp U.inclBdR :=
  ⟨fun h ↦ h.comp_eq, fun h ↦ ⟨h⟩⟩

/-- Pointwise evaluation identity for a compatible untilt uniformizer chart: applying
`U.laurentEquiv` after `U.inclBdR` embeds `U.powerEquiv x` into `LaurentSeries Csharp`. -/
@[simp, grind =]
theorem IsCompatibleChart.laurentEquiv_inclBdR
    (U : UntiltUniformizerChart BdR BdRPlus Csharp) [IsCompatibleChart U] (x : BdRPlus) :
    U.laurentEquiv (U.inclBdR x) =
      algebraMap (PowerSeries Csharp) (LaurentSeries Csharp) (U.powerEquiv x) :=
  (DFunLike.congr_fun (IsCompatibleChart.comp_eq (U := U)) x).symm

end IsCompatibleChartAPI

namespace UntiltUniformizerChart

section Basic

variable {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]

/-- Projection `inclBdR` of an explicitly constructed `UntiltUniformizerChart`. -/
@[simp]
theorem mk_inclBdR (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp) :
    (mk inclBdR laurentEquiv powerEquiv).inclBdR = inclBdR :=
  rfl

/-- Projection `laurentEquiv` of an explicitly constructed `UntiltUniformizerChart`. -/
@[simp]
theorem mk_laurentEquiv (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp) :
    (mk inclBdR laurentEquiv powerEquiv).laurentEquiv = laurentEquiv :=
  rfl

/-- Projection `powerEquiv` of an explicitly constructed `UntiltUniformizerChart`. -/
@[simp]
theorem mk_powerEquiv (inclBdR : BdRPlus →+* BdR) (laurentEquiv : BdR ≃+* LaurentSeries Csharp)
    (powerEquiv : BdRPlus ≃+* PowerSeries Csharp) :
    (mk inclBdR laurentEquiv powerEquiv).powerEquiv = powerEquiv :=
  rfl

end Basic

section Canonical

variable (Csharp : Type*) [CommRing Csharp]

/-- Canonical formal Laurent untilt uniformizer chart over $C^\sharp$, with
$B_{\mathrm{dR}} = C^\sharp((\xi))$, $B_{\mathrm{dR}}^+ = C^\sharp[[\xi]]$,
$i_{\mathrm{dR}} = \iota_{C^\sharp}$, and identity ring equivalences. -/
noncomputable def canonical :
    UntiltUniformizerChart (LaurentSeries Csharp) (PowerSeries Csharp) Csharp where
  inclBdR := algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)
  laurentEquiv := RingEquiv.refl (LaurentSeries Csharp)
  powerEquiv := RingEquiv.refl (PowerSeries Csharp)

/-- Explicit constructor presentation of `UntiltUniformizerChart.canonical`. -/
theorem canonical_def :
    canonical Csharp =
      { inclBdR := algebraMap (PowerSeries Csharp) (LaurentSeries Csharp)
        laurentEquiv := RingEquiv.refl (LaurentSeries Csharp)
        powerEquiv := RingEquiv.refl (PowerSeries Csharp) } := by
  exact Eq.refl (canonical Csharp)

/-- Integral period inclusion of `UntiltUniformizerChart.canonical`. -/
@[simp, grind =]
theorem canonical_inclBdR :
    (canonical Csharp).inclBdR = algebraMap (PowerSeries Csharp) (LaurentSeries Csharp) := by
  exact Eq.refl (canonical Csharp).inclBdR

/-- Laurent-series ring equivalence of `UntiltUniformizerChart.canonical`. -/
@[simp, grind =]
theorem canonical_laurentEquiv :
    (canonical Csharp).laurentEquiv = RingEquiv.refl (LaurentSeries Csharp) := by
  exact Eq.refl (canonical Csharp).laurentEquiv

/-- Power-series ring equivalence of `UntiltUniformizerChart.canonical`. -/
@[simp, grind =]
theorem canonical_powerEquiv :
    (canonical Csharp).powerEquiv = RingEquiv.refl (PowerSeries Csharp) := by
  exact Eq.refl (canonical Csharp).powerEquiv

/-- For every commutative ring $C^\sharp$, the canonical formal Laurent chart
`UntiltUniformizerChart.canonical Csharp` is compatible. -/
instance instIsCompatibleChartCanonical : IsCompatibleChart (canonical Csharp) := by
  exact ⟨Eq.refl _⟩

end Canonical

section QuotientEquiv

variable {BdR BdRPlus Csharp : Type*} [CommRing BdR] [CommRing BdRPlus] [CommRing Csharp]

/-- Canonical bijection between the de Rham $\mathrm{GL}_n$ loop quotient
$\mathrm{GL}_n(B_{\mathrm{dR}}) / \mathrm{im}(\mathrm{GL}_n(i_{\mathrm{dR}}))$ and the algebraic
affine Grassmannian $\mathrm{Gr}_{\mathrm{GL}_n}^{\mathrm{alg}}(C^\sharp)$ induced by a compatible
untilt uniformizer chart. -/
noncomputable def loopQuotientEquiv (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n] :
    (Matrix.GeneralLinearGroup n BdR ⧸
      (Matrix.GeneralLinearGroup.map U.inclBdR).range) ≃ AlgGrGL n Csharp :=
  loopQuotientEquivOfRingEquiv n U.inclBdR U.laurentEquiv U.powerEquiv IsCompatibleChart.comp_eq

/-- Explicit formula for `UntiltUniformizerChart.loopQuotientEquiv` via
`PaperLib.AlgebraicGeometry.Shtuka.loopQuotientEquivOfRingEquiv`. -/
theorem loopQuotientEquiv_def (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n] :
    U.loopQuotientEquiv n =
      loopQuotientEquivOfRingEquiv n U.inclBdR U.laurentEquiv U.powerEquiv
        IsCompatibleChart.comp_eq := by
  exact Eq.refl (U.loopQuotientEquiv n)

/-- Forward coset evaluation of `UntiltUniformizerChart.loopQuotientEquiv`. -/
@[simp, grind =]
theorem loopQuotientEquiv_mk (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n]
    (g : Matrix.GeneralLinearGroup n BdR) :
    U.loopQuotientEquiv n (QuotientGroup.mk g) =
      QuotientGroup.mk (Matrix.GeneralLinearGroup.map (U.laurentEquiv : BdR →+* _) g) := by
  exact loopQuotientEquivOfRingEquiv_mk n U.inclBdR U.laurentEquiv U.powerEquiv
    IsCompatibleChart.comp_eq g

/-- Inverse coset evaluation of `UntiltUniformizerChart.loopQuotientEquiv`. -/
@[simp, grind =]
theorem loopQuotientEquiv_symm_mk (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n]
    (g' : LoopGL n Csharp) :
    (U.loopQuotientEquiv n).symm (QuotientGroup.mk g') =
      QuotientGroup.mk (Matrix.GeneralLinearGroup.map (U.laurentEquiv.symm : _ →+* BdR) g') := by
  exact loopQuotientEquivOfRingEquiv_symm_mk n U.inclBdR U.laurentEquiv U.powerEquiv
    IsCompatibleChart.comp_eq g'

/-- Canonical bijection between the fixed-point loci of intertwined endomorphisms on the de Rham
and algebraic $\mathrm{GL}_n$ loop quotients induced by a compatible untilt uniformizer chart. -/
noncomputable def loopQuotientFixedPointsEquiv (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n]
    (σ_BdR : (Matrix.GeneralLinearGroup n BdR ⧸
      (Matrix.GeneralLinearGroup.map U.inclBdR).range) →
      (Matrix.GeneralLinearGroup n BdR ⧸ (Matrix.GeneralLinearGroup.map U.inclBdR).range))
    (σ_alg : AlgGrGL n Csharp → AlgGrGL n Csharp)
    (hIntertwine : ∀ x, U.loopQuotientEquiv n (σ_BdR x) = σ_alg (U.loopQuotientEquiv n x)) :
    Function.fixedPoints σ_BdR ≃ Function.fixedPoints σ_alg :=
  (U.loopQuotientEquiv n).subtypeEquiv fun x ↦ by
    rw [Function.mem_fixedPoints_iff, Function.mem_fixedPoints_iff, ← hIntertwine,
      (U.loopQuotientEquiv n).injective.eq_iff]

/-- Explicit `Equiv.subtypeEquiv` presentation of
`UntiltUniformizerChart.loopQuotientFixedPointsEquiv`. -/
theorem loopQuotientFixedPointsEquiv_def (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n]
    (σ_BdR : (Matrix.GeneralLinearGroup n BdR ⧸
      (Matrix.GeneralLinearGroup.map U.inclBdR).range) →
      (Matrix.GeneralLinearGroup n BdR ⧸ (Matrix.GeneralLinearGroup.map U.inclBdR).range))
    (σ_alg : AlgGrGL n Csharp → AlgGrGL n Csharp)
    (hIntertwine : ∀ x, U.loopQuotientEquiv n (σ_BdR x) = σ_alg (U.loopQuotientEquiv n x)) :
    U.loopQuotientFixedPointsEquiv n σ_BdR σ_alg hIntertwine =
      (U.loopQuotientEquiv n).subtypeEquiv fun x ↦ by
        rw [Function.mem_fixedPoints_iff, Function.mem_fixedPoints_iff, ← hIntertwine,
          (U.loopQuotientEquiv n).injective.eq_iff] := by
  exact Eq.refl (U.loopQuotientFixedPointsEquiv n σ_BdR σ_alg hIntertwine)

/-- Underlying-coset evaluation of `UntiltUniformizerChart.loopQuotientFixedPointsEquiv`. -/
@[simp, grind =]
theorem coe_loopQuotientFixedPointsEquiv_apply (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n]
    (σ_BdR : (Matrix.GeneralLinearGroup n BdR ⧸
      (Matrix.GeneralLinearGroup.map U.inclBdR).range) →
      (Matrix.GeneralLinearGroup n BdR ⧸ (Matrix.GeneralLinearGroup.map U.inclBdR).range))
    (σ_alg : AlgGrGL n Csharp → AlgGrGL n Csharp)
    (hIntertwine : ∀ x, U.loopQuotientEquiv n (σ_BdR x) = σ_alg (U.loopQuotientEquiv n x))
    (x : Function.fixedPoints σ_BdR) :
    (U.loopQuotientFixedPointsEquiv n σ_BdR σ_alg hIntertwine x : AlgGrGL n Csharp) =
      U.loopQuotientEquiv n x := by
  exact Eq.refl (U.loopQuotientFixedPointsEquiv n σ_BdR σ_alg hIntertwine x : AlgGrGL n Csharp)

/-- Underlying-coset evaluation of the inverse of
`UntiltUniformizerChart.loopQuotientFixedPointsEquiv`. -/
@[simp, grind =]
theorem coe_loopQuotientFixedPointsEquiv_symm_apply (U : UntiltUniformizerChart BdR BdRPlus Csharp)
    [IsCompatibleChart U] (n : Type*) [DecidableEq n] [Fintype n]
    (σ_BdR : (Matrix.GeneralLinearGroup n BdR ⧸
      (Matrix.GeneralLinearGroup.map U.inclBdR).range) →
      (Matrix.GeneralLinearGroup n BdR ⧸ (Matrix.GeneralLinearGroup.map U.inclBdR).range))
    (σ_alg : AlgGrGL n Csharp → AlgGrGL n Csharp)
    (hIntertwine : ∀ x, U.loopQuotientEquiv n (σ_BdR x) = σ_alg (U.loopQuotientEquiv n x))
    (y : Function.fixedPoints σ_alg) :
    ((U.loopQuotientFixedPointsEquiv n σ_BdR σ_alg hIntertwine).symm y :
        Matrix.GeneralLinearGroup n BdR ⧸ (Matrix.GeneralLinearGroup.map U.inclBdR).range) =
      (U.loopQuotientEquiv n).symm y := by
  exact Eq.refl
    ((U.loopQuotientFixedPointsEquiv n σ_BdR σ_alg hIntertwine).symm y :
      Matrix.GeneralLinearGroup n BdR ⧸ (Matrix.GeneralLinearGroup.map U.inclBdR).range)

end QuotientEquiv

section Witnesses

/-- Positive non-vacuity witness for `PaperLib.AlgebraicGeometry.Shtuka.IsCompatibleChart` over
the nontrivial ring $\mathbb{Q}$, with nontrivial $\mathrm{GL}_n$ affine Grassmannian coset
spaces. -/
theorem exists_isCompatibleChart :
    ∃ (BdR BdRPlus Csharp : Type) (_ : CommRing BdR) (_ : CommRing BdRPlus)
      (_ : CommRing Csharp),
      Nontrivial Csharp ∧ Nontrivial (AlgGrGL (Fin 1) Csharp) ∧
        Nontrivial (AlgGrGL (Fin 2) Csharp) ∧
        ∃ U : UntiltUniformizerChart BdR BdRPlus Csharp, IsCompatibleChart U :=
  ⟨LaurentSeries ℚ, PowerSeries ℚ, ℚ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, canonical ℚ, inferInstance⟩

/-- Non-tautology witness for `PaperLib.AlgebraicGeometry.Shtuka.IsCompatibleChart` over
$\mathbb{Q} \times \mathbb{Q}$: swapping the two factors coefficientwise on
$(\mathbb{Q} \times \mathbb{Q})[[\xi]]$ while keeping $i_{\mathrm{dR}} =
\iota_{\mathbb{Q} \times \mathbb{Q}}$ and $\phi = \mathrm{id}$ yields an incompatible chart. -/
theorem exists_not_isCompatibleChart :
    ∃ U : UntiltUniformizerChart (LaurentSeries (ℚ × ℚ)) (PowerSeries (ℚ × ℚ)) (ℚ × ℚ),
      ¬ IsCompatibleChart U := by
  let swapPow : PowerSeries (ℚ × ℚ) ≃+* PowerSeries (ℚ × ℚ) :=
    { PowerSeries.map (RingEquiv.prodComm (R := ℚ) (S := ℚ)).toRingHom with
      invFun := PowerSeries.map (RingEquiv.prodComm (R := ℚ) (S := ℚ)).toRingHom
      left_inv := fun f ↦ by ext d <;> simp
      right_inv := fun f ↦ by ext d <;> simp }
  refine ⟨⟨algebraMap (PowerSeries (ℚ × ℚ)) (LaurentSeries (ℚ × ℚ)),
    RingEquiv.refl (LaurentSeries (ℚ × ℚ)), swapPow⟩, fun hU ↦ ?_⟩
  have hEval := DFunLike.congr_fun hU.comp_eq (PowerSeries.C ((1 : ℚ), (0 : ℚ)))
  have hCoeff := congrArg (fun f : LaurentSeries (ℚ × ℚ) ↦ f.coeff 0) hEval
  simp [swapPow] at hCoeff

end Witnesses

end UntiltUniformizerChart

end UntiltCharts

end PaperLib.AlgebraicGeometry.Shtuka
