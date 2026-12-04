module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.DyerLashof.Defs
public import PaperLib.AlgebraicTopology.DyerLashof.InfiniteLoopSpace
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.DualSteenrod
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.ThomAntipode
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Mod-$2$ Steenrod Algebra $\mathcal{A}$, Mod-$2$ Singular Homology, and Kronecker Duality

Constructs the mod-$2$ Steenrod algebra $\mathcal{A}$ via its Adem quotient presentation on
`FreeAlgebra (ZMod 2) ℕ` together with its augmentation ideal $\overline{\mathcal{A}}$ and right
$\mathcal{A}$-module representation on modules with opposite-Adem downward Steenrod operations,
equips topological spaces $X \in \mathsf{Top}$ with externally graded mod-$2$ singular homology
$H_*(X; \mathbb{Z}/2\mathbb{Z}) = \bigoplus_n H_n(X; \mathbb{Z}/2\mathbb{Z})$ and the universal
coefficient Kronecker pairing $\langle -, - \rangle_{X, n}$, proves Kronecker point-separation,
uniqueness and dual Steenrod properties of Kronecker-dual downward operations, transfer of graded
Adem relations to `SatisfiesOppositeAdemRelations`, and the standard Lean axioms one-point base case
and
$P_0 = 0$ sharpness counterexample.

## Main declarations

- **Mod-$2$ Steenrod algebra $\mathcal{A}$ (`namespace AlgebraicTopology`)**:
  - `ModTwoSteenrodRel`, `ModTwoSteenrodAlgebra`, `steenrodSqGen`,
    `satisfiesAdemRelations_steenrodSqGen`, `modTwoSteenrodLift`, `steenrodSqGen_one_mul_two_ne`,
    `steenrodAugmentation`, `steenrodAugmentationIdeal`, `modTwoSteenrodRightEndHom`,
    `modTwoSteenrodRightModule`, `IsModTwoSteenrodAnnihilated`,
    `isModTwoSteenrodAnnihilated_iff_isSteenrodAnnihilated`.
- **Mod-$2$ singular homology and Kronecker Steenrod duality (`namespace TopCat`)**:
  - `modTwoHomologyObj`, `modTwoHomology`, `ModTwoHomology`, `modTwoHomologyPiece`,
    `modTwoHomologyPieceEquiv`, `modTwoHomologyMap`, `modTwoPointClass`, `modTwoGradedSqModule`,
    `AlgebraicTopology.qsZeroClassZero`, `AlgebraicTopology.qsZeroClassOne`,
    `modTwoKroneckerEquiv`, `modTwoKronecker`, `modTwoTotalKronecker`,
    `eq_of_forall_modTwoKronecker_eq`, `IsKroneckerDualSteenrod`,
    `IsKroneckerDualSteenrod.eq_of_isKroneckerDualSteenrod`,
    `IsKroneckerDualSteenrod.isDualSteenrodModule`,
    `IsKroneckerDualSteenrod.steenrodP_mem_piece_zero_eq_zero`,
    `IsKroneckerDualSteenrod.steenrodP_eq_zero_of_two_mul_gt`,
    `IsKroneckerDualSteenrod.satisfiesOppositeAdemRelations`.
- **One-point base case and sharpness counterexample (`namespace TopCat`) (under standard Lean
  axioms)**:
  - `nontrivial_modTwoHomology_of_unique`, `subsingleton_modTwoHomology_of_unique_of_pos`,
    `punitModTwoSteenrodSquares`, `isSteenrodAlgebra_punitModTwoSteenrodSquares`,
    `satisfiesGradedAdem_punitModTwoSteenrodSquares`, `punitModTwoDualSteenrodOps`,
    `isKroneckerDualSteenrod_punit`, `not_isKroneckerDualSteenrod_zeroDualSteenrodOps_punit`.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped DirectSum

universe u

/-! ### Part 1: The Mod-$2$ Steenrod Algebra $\mathcal{A}$ and Opposite-Adem Right Actions -/

namespace AlgebraicTopology

/-- Defining relations of the mod-$2$ Steenrod algebra $\mathcal{A}$ on
`FreeAlgebra (ZMod 2) ℕ`: $\mathrm{Sq}^0 = 1$ and the mod-$2$ Adem relations for $0 < a < 2b$. -/
inductive ModTwoSteenrodRel : FreeAlgebra (ZMod 2) ℕ → FreeAlgebra (ZMod 2) ℕ → Prop
  /-- Degree-$0$ identity normalization $\mathrm{Sq}^0 = 1$. -/
  | sqZero : ModTwoSteenrodRel (FreeAlgebra.ι (ZMod 2) 0) 1
  /-- Mod-$2$ Adem relation for $0 < a < 2 b$. -/
  | adem {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) :
      ModTwoSteenrodRel (FreeAlgebra.ι (ZMod 2) a * FreeAlgebra.ι (ZMod 2) b)
        (∑ j ∈ Finset.range (a / 2 + 1),
          ((ademCoeff a b j).val : FreeAlgebra (ZMod 2) ℕ) *
            (FreeAlgebra.ι (ZMod 2) (a + b - j) * FreeAlgebra.ι (ZMod 2) j))

/-- The mod-$2$ Steenrod algebra $\mathcal{A}$, presented as the quotient of
`FreeAlgebra (ZMod 2) ℕ` by `ModTwoSteenrodRel`. -/
abbrev ModTwoSteenrodAlgebra : Type := RingQuot ModTwoSteenrodRel

/-- Canonical quotient $\mathbb{Z}/2\mathbb{Z}$-algebra map
`FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] ModTwoSteenrodAlgebra`. -/
@[expose] def modTwoSteenrodQuotHom : FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] ModTwoSteenrodAlgebra :=
  RingQuot.mkAlgHom (ZMod 2) ModTwoSteenrodRel

/-- Definitional unfolding of `AlgebraicTopology.modTwoSteenrodQuotHom`. -/
lemma modTwoSteenrodQuotHom_def :
    modTwoSteenrodQuotHom = RingQuot.mkAlgHom (ZMod 2) ModTwoSteenrodRel := rfl

/-- The $r$-th Steenrod square generator $\mathrm{Sq}^r \in \mathcal{A}$. -/
@[expose] def steenrodSqGen (r : ℕ) : ModTwoSteenrodAlgebra :=
  modTwoSteenrodQuotHom (FreeAlgebra.ι (ZMod 2) r)

/-- Definitional unfolding of `AlgebraicTopology.steenrodSqGen`. -/
lemma steenrodSqGen_def (r : ℕ) :
    steenrodSqGen r = modTwoSteenrodQuotHom (FreeAlgebra.ι (ZMod 2) r) := rfl

/-- In `ModTwoSteenrodAlgebra`, $\mathrm{Sq}^0 = 1$. -/
@[simp, grind =] theorem steenrodSqGen_zero : steenrodSqGen 0 = 1 := by
  have hrel := RingQuot.mkAlgHom_rel (ZMod 2) ModTwoSteenrodRel.sqZero
  rw [map_one] at hrel
  exact hrel

/-- The generators `steenrodSqGen` in `ModTwoSteenrodAlgebra` satisfy `SatisfiesAdemRelations`. -/
theorem satisfiesAdemRelations_steenrodSqGen : SatisfiesAdemRelations steenrodSqGen := by
  refine ⟨steenrodSqGen_zero, fun a b ha hab ↦ ?_⟩
  have hrel := RingQuot.mkAlgHom_rel (ZMod 2) (ModTwoSteenrodRel.adem ha hab)
  rw [map_mul, map_sum] at hrel
  refine hrel.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [map_mul, map_mul, map_natCast]
  rfl

private lemma modTwoSteenrodLift_rel {B : Type*} [Ring B] [Algebra (ZMod 2) B] {sq : ℕ → B}
    (hAdem : SatisfiesAdemRelations sq) {x y : FreeAlgebra (ZMod 2) ℕ}
    (h : ModTwoSteenrodRel x y) :
    FreeAlgebra.lift (ZMod 2) sq x = FreeAlgebra.lift (ZMod 2) sq y := by
  rcases h with _ | ⟨ha, hab⟩
  · simp [hAdem.sq_zero]
  · rw [map_mul, map_sum, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, hAdem.adem ha hab]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_mul, map_mul, map_natCast, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]

/-- Universal $\mathbb{Z}/2\mathbb{Z}$-algebra lift `ModTwoSteenrodAlgebra →ₐ[ZMod 2] B` associated
to any sequence `sq : ℕ → B` satisfying `SatisfiesAdemRelations`. -/
def modTwoSteenrodLift {B : Type*} [Ring B] [Algebra (ZMod 2) B] (sq : ℕ → B)
    (hAdem : SatisfiesAdemRelations sq) : ModTwoSteenrodAlgebra →ₐ[ZMod 2] B :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) sq, fun _ _ h ↦ modTwoSteenrodLift_rel hAdem h⟩

/-- `modTwoSteenrodLift` sends `steenrodSqGen r` to `sq r`. -/
@[simp, grind =] theorem modTwoSteenrodLift_steenrodSqGen {B : Type*} [Ring B] [Algebra (ZMod 2) B]
    (sq : ℕ → B) (hAdem : SatisfiesAdemRelations sq) (r : ℕ) :
    modTwoSteenrodLift sq hAdem (steenrodSqGen r) = sq r := by
  rw [modTwoSteenrodLift, steenrodSqGen_def, modTwoSteenrodQuotHom_def,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Uniqueness of $\mathbb{Z}/2\mathbb{Z}$-algebra maps out of `ModTwoSteenrodAlgebra`. -/
theorem modTwoSteenrodAlgebra_algHom_ext {B : Type*} [Ring B] [Algebra (ZMod 2) B]
    {f g : ModTwoSteenrodAlgebra →ₐ[ZMod 2] B}
    (h : ∀ r : ℕ, f (steenrodSqGen r) = g (steenrodSqGen r)) : f = g :=
  RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun r ↦ by
    simpa [steenrodSqGen_def, modTwoSteenrodQuotHom_def] using h r

/-- Non-commutativity of the mod-$2$ Steenrod algebra $\mathcal{A}$:
$\mathrm{Sq}^1 \mathrm{Sq}^2 \neq \mathrm{Sq}^2 \mathrm{Sq}^1$. -/
theorem steenrodSqGen_one_mul_two_ne :
    steenrodSqGen 1 * steenrodSqGen 2 ≠ steenrodSqGen 2 * steenrodSqGen 1 := fun h ↦ by
  have heval := congrArg (modTwoSteenrodLift rp4SqEnd rp4SqEnd_satisfiesAdemRelations) h
  simp only [map_mul, modTwoSteenrodLift_steenrodSqGen] at heval
  exact rp4SqEnd_one_mul_two_ne_two_mul_one heval

/-- `ModTwoSteenrodAlgebra` is nontrivial ($1 \neq 0$). -/
instance instNontrivialModTwoSteenrodAlgebra : Nontrivial ModTwoSteenrodAlgebra :=
  ⟨⟨steenrodSqGen 1 * steenrodSqGen 2, steenrodSqGen 2 * steenrodSqGen 1,
    steenrodSqGen_one_mul_two_ne⟩⟩

private lemma satisfiesAdemRelations_augmentationSeq :
    SatisfiesAdemRelations (fun r : ℕ ↦ if r = 0 then (1 : ZMod 2) else 0) := by
  refine ⟨rfl, fun a b ha hab ↦ ?_⟩
  have hb : b ≠ 0 := by omega
  simp only [Nat.ne_of_gt ha, hb, ↓reduceIte, mul_zero]
  symm
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have habj : a + b - j ≠ 0 := by rw [Finset.mem_range] at hj; omega
  simp [habj]

/-- Augmentation $\varepsilon \colon \mathcal{A} \to \mathbb{Z}/2\mathbb{Z}$ sending
$\mathrm{Sq}^0 \mapsto 1$ and $\mathrm{Sq}^r \mapsto 0$ for $r \ge 1$. -/
def steenrodAugmentation : ModTwoSteenrodAlgebra →ₐ[ZMod 2] ZMod 2 :=
  modTwoSteenrodLift (fun r ↦ if r = 0 then 1 else 0) satisfiesAdemRelations_augmentationSeq

/-- Evaluation of `steenrodAugmentation` on `steenrodSqGen r`. -/
@[simp, grind =] theorem steenrodAugmentation_steenrodSqGen (r : ℕ) :
    steenrodAugmentation (steenrodSqGen r) = if r = 0 then 1 else 0 :=
  modTwoSteenrodLift_steenrodSqGen _ _ r

/-- Evaluation of `steenrodAugmentation` on positive-degree generators `steenrodSqGen r` ($r > 0$).
-/
theorem steenrodAugmentation_steenrodSqGen_of_pos {r : ℕ} (hr : 0 < r) :
    steenrodAugmentation (steenrodSqGen r) = 0 := by
  simp [Nat.ne_of_gt hr]

/-- The augmentation ideal $\overline{\mathcal{A}} = \ker(\varepsilon)$ of positive-degree elements
in `ModTwoSteenrodAlgebra`. -/
def steenrodAugmentationIdeal : Ideal ModTwoSteenrodAlgebra :=
  RingHom.ker steenrodAugmentation.toRingHom

/-- Membership in `steenrodAugmentationIdeal` holds iff `steenrodAugmentation θ = 0`. -/
@[simp, grind =] theorem mem_steenrodAugmentationIdeal_iff (θ : ModTwoSteenrodAlgebra) :
    θ ∈ steenrodAugmentationIdeal ↔ steenrodAugmentation θ = 0 := Iff.rfl

/-- Every positive-degree generator `steenrodSqGen r` ($r > 0$) lies in
`steenrodAugmentationIdeal`. -/
theorem steenrodSqGen_mem_steenrodAugmentationIdeal {r : ℕ} (hr : 0 < r) :
    steenrodSqGen r ∈ steenrodAugmentationIdeal :=
  steenrodAugmentation_steenrodSqGen_of_pos hr

/-- Every element of `ModTwoSteenrodAlgebra` lies in the subalgebra generated by `steenrodSqGen`. -/
theorem adjoin_range_steenrodSqGen_eq_top :
    Algebra.adjoin (ZMod 2) (Set.range steenrodSqGen) = ⊤ := by
  rw [eq_top_iff]
  rintro θ -
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) ModTwoSteenrodRel θ
  change modTwoSteenrodQuotHom x ∈ Algebra.adjoin (ZMod 2) (Set.range steenrodSqGen)
  induction x using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | grade1 r => exact Algebra.subset_adjoin ⟨r, rfl⟩
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- If a sequence $p : \mathbb{N} \to B$ satisfies `SatisfiesOppositeAdemRelations`, then
$r \mapsto p(r)^{\mathrm{op}}$ in $B^{\mathrm{op}}$ satisfies `SatisfiesAdemRelations`. -/
theorem satisfiesAdemRelations_op_of_opposite {B : Type*} [Semiring B] {p : ℕ → B}
    (hOpp : SatisfiesOppositeAdemRelations p) :
    SatisfiesAdemRelations (fun r ↦ MulOpposite.op (p r)) := by
  refine ⟨by dsimp; rw [hOpp.sq_zero]; rfl, fun a b ha hab ↦ ?_⟩
  let opHom : B →+ Bᵐᵒᵖ := ⟨⟨MulOpposite.op, MulOpposite.op_zero⟩, MulOpposite.op_add⟩
  change opHom (p b * p a) = _
  rw [hOpp.opposite_adem ha hab, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← nsmul_eq_mul, map_nsmul opHom]
  change (ademCoeff a b c).val • MulOpposite.op (p c * p (a + b - c)) = _
  rw [MulOpposite.op_mul, nsmul_eq_mul]

/-- Covariant $\mathbb{Z}/2\mathbb{Z}$-algebra representation
$\mathcal{A}^{\mathrm{op}} \to \mathrm{End}_{\mathbb{Z}/2\mathbb{Z}}(M)$ induced by downward
Steenrod operations satisfying `SatisfiesOppositeAdemRelations`. -/
def modTwoSteenrodRightEndHom {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [DualSteenrodOps (ZMod 2) M]
    (hOpp : SatisfiesOppositeAdemRelations
      (fun r ↦ (steenrodP (R := ZMod 2) (M := M) r : Module.End (ZMod 2) M))) :
    ModTwoSteenrodAlgebraᵐᵒᵖ →ₐ[ZMod 2] Module.End (ZMod 2) M :=
  let φ := modTwoSteenrodLift
    (fun r ↦ MulOpposite.op (steenrodP (R := ZMod 2) (M := M) r : Module.End (ZMod 2) M))
    (satisfiesAdemRelations_op_of_opposite hOpp)
  { toFun x := (φ x.unop).unop
    map_one' := by simp [φ]
    map_mul' x y := by
      change (φ (y.unop * x.unop)).unop = (φ x.unop).unop * (φ y.unop).unop
      rw [map_mul, MulOpposite.unop_mul]
    map_zero' := by simp [φ]
    map_add' x y := by
      change (φ (x.unop + y.unop)).unop = (φ x.unop).unop + (φ y.unop).unop
      rw [map_add, MulOpposite.unop_add]
    commutes' c := by
      change (φ (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c)).unop =
        algebraMap (ZMod 2) (Module.End (ZMod 2) M) c
      rw [AlgHom.commutes]; rfl }

/-- Evaluation of `modTwoSteenrodRightEndHom` on `(steenrodSqGen r)^{\mathrm{op}}$ recovers
`steenrodP r`. -/
@[simp, grind =] theorem modTwoSteenrodRightEndHom_op_steenrodSqGen {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [DualSteenrodOps (ZMod 2) M]
    (hOpp : SatisfiesOppositeAdemRelations
      (fun r ↦ (steenrodP (R := ZMod 2) (M := M) r : Module.End (ZMod 2) M))) (r : ℕ) :
    modTwoSteenrodRightEndHom hOpp (MulOpposite.op (steenrodSqGen r)) =
      steenrodP (R := ZMod 2) (M := M) r := by
  simp [modTwoSteenrodRightEndHom]

/-- Canonical right $\mathcal{A}$-module structure (`Module ModTwoSteenrodAlgebraᵐᵒᵖ M`) induced by
downward Steenrod operations satisfying `SatisfiesOppositeAdemRelations`. -/
abbrev modTwoSteenrodRightModule {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [DualSteenrodOps (ZMod 2) M]
    (hOpp : SatisfiesOppositeAdemRelations
      (fun r ↦ (steenrodP (R := ZMod 2) (M := M) r : Module.End (ZMod 2) M))) :
    Module ModTwoSteenrodAlgebraᵐᵒᵖ M :=
  Module.compHom M (modTwoSteenrodRightEndHom hOpp).toRingHom

/-- An element $z$ of a right $\mathcal{A}$-module $M$ (`Module ModTwoSteenrodAlgebraᵐᵒᵖ M`) is
*$\mathcal{A}$-annihilated* if $z \cdot \theta = 0$ for every $\theta \in \overline{\mathcal{A}}$.
-/
def IsModTwoSteenrodAnnihilated {M : Type*} [AddCommMonoid M] [Module ModTwoSteenrodAlgebraᵐᵒᵖ M]
    (z : M) : Prop :=
  ∀ θ ∈ steenrodAugmentationIdeal, MulOpposite.op θ • z = 0

/-- Definitional unfolding of `AlgebraicTopology.IsModTwoSteenrodAnnihilated`. -/
@[grind =] theorem isModTwoSteenrodAnnihilated_iff {M : Type*} [AddCommMonoid M]
    [Module ModTwoSteenrodAlgebraᵐᵒᵖ M] (z : M) :
    IsModTwoSteenrodAnnihilated z ↔
      ∀ θ ∈ steenrodAugmentationIdeal, MulOpposite.op θ • z = 0 := Iff.rfl

/-- Under any right $\mathcal{A}$-module structure where $\mathrm{Sq}^r$ acts via `steenrodP r`
(with `SatisfiesOppositeAdemRelations`), $\overline{\mathcal{A}}$-annihilation is equivalent to
`IsSteenrodAnnihilated` ($P_r(z) = 0$ for all $r > 0$). -/
theorem isModTwoSteenrodAnnihilated_iff_isSteenrodAnnihilated {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [DualSteenrodOps (ZMod 2) M] [Module ModTwoSteenrodAlgebraᵐᵒᵖ M]
    (hOpp : SatisfiesOppositeAdemRelations
      (fun r ↦ (steenrodP (R := ZMod 2) (M := M) r : Module.End (ZMod 2) M)))
    (hsmul : ∀ (θ : ModTwoSteenrodAlgebra) (z : M),
      MulOpposite.op θ • z = modTwoSteenrodRightEndHom hOpp (MulOpposite.op θ) z)
    (z : M) :
    IsModTwoSteenrodAnnihilated z ↔ IsSteenrodAnnihilated (R := ZMod 2) z := by
  refine ⟨fun h r hr ↦ ?_, fun hz θ hθ ↦ ?_⟩
  · have hmem := steenrodSqGen_mem_steenrodAugmentationIdeal hr
    have h0 := h (steenrodSqGen r) hmem
    rwa [hsmul, modTwoSteenrodRightEndHom_op_steenrodSqGen] at h0
  · let S : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra :=
      { carrier := {φ | modTwoSteenrodRightEndHom hOpp (MulOpposite.op φ) z =
            steenrodAugmentation φ • z}
        mul_mem' {a b} ha hb := by
          have ha' : modTwoSteenrodRightEndHom hOpp (MulOpposite.op a) z =
            steenrodAugmentation a • z := ha
          have hb' : modTwoSteenrodRightEndHom hOpp (MulOpposite.op b) z =
            steenrodAugmentation b • z := hb
          change (modTwoSteenrodRightEndHom hOpp (MulOpposite.op b * MulOpposite.op a)) z =
            steenrodAugmentation (a * b) • z
          rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ha', map_smul, hb',
            smul_smul, ← map_mul]
        one_mem' := by
          change modTwoSteenrodRightEndHom hOpp 1 z = steenrodAugmentation 1 • z
          simp
        add_mem' {a b} ha hb := by
          have ha' : modTwoSteenrodRightEndHom hOpp (MulOpposite.op a) z =
            steenrodAugmentation a • z := ha
          have hb' : modTwoSteenrodRightEndHom hOpp (MulOpposite.op b) z =
            steenrodAugmentation b • z := hb
          change (modTwoSteenrodRightEndHom hOpp (MulOpposite.op a + MulOpposite.op b)) z =
            steenrodAugmentation (a + b) • z
          rw [map_add, LinearMap.add_apply, ha', hb', map_add, add_smul]
        zero_mem' := by
          change modTwoSteenrodRightEndHom hOpp 0 z = steenrodAugmentation 0 • z
          simp
        algebraMap_mem' c := by
          have hc : MulOpposite.op (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c) =
              algebraMap (ZMod 2) ModTwoSteenrodAlgebraᵐᵒᵖ c := rfl
          change (modTwoSteenrodRightEndHom hOpp
              (MulOpposite.op (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c))) z =
            steenrodAugmentation (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c) • z
          rw [hc, AlgHom.commutes, AlgHom.commutes]; rfl }
    have htop : S = ⊤ := by
      rw [← top_le_iff, ← adjoin_range_steenrodSqGen_eq_top, Algebra.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      change modTwoSteenrodRightEndHom hOpp (MulOpposite.op (steenrodSqGen r)) z =
        steenrodAugmentation (steenrodSqGen r) • z
      rw [modTwoSteenrodRightEndHom_op_steenrodSqGen, steenrodAugmentation_steenrodSqGen]
      rcases eq_or_ne r 0 with rfl | hr
      · simp [hOpp.sq_zero]
      · simp [hr, hz r (Nat.pos_of_ne_zero hr)]
    have hθS : modTwoSteenrodRightEndHom hOpp (MulOpposite.op θ) z =
        steenrodAugmentation θ • z := by
      change θ ∈ S
      rw [htop]
      exact Algebra.mem_top
    have hθ0 : steenrodAugmentation θ = 0 := hθ
    rw [hsmul, hθS, hθ0, zero_smul]

end AlgebraicTopology

/-! ### Part 2: Mod-$2$ Singular Homology and Kronecker Steenrod Duality -/

namespace TopCat

private theorem zmod2_baer (M : Type u) [AddCommGroup M] [Module (ZMod 2) M] :
    Module.Baer (ZMod 2) M := by
  intro J g
  by_cases h1 : (1 : ZMod 2) ∈ J
  · have htop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J h1 isUnit_one
    subst htop
    exact ⟨g.comp (LinearEquiv.ofTop ⊤ rfl).symm.toLinearMap, fun _ _ ↦ rfl⟩
  · refine ⟨0, fun x hx ↦ ?_⟩
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) x with rfl | rfl
    · change 0 = g 0
      rw [map_zero]
    · exact (h1 hx).elim

private theorem injective_module_zmod2 : Module.Injective (ZMod 2) (ZMod 2) :=
  Module.Baer.injective (zmod2_baer (ZMod 2))

/-- `ModuleCat.of (ZMod 2) (ZMod 2)` is an injective object in `ModuleCat.{0} (ZMod 2)`. -/
theorem injective_moduleCat_zmod2 :
    CategoryTheory.Injective (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  @Module.injective_object_of_injective_module (ZMod 2) (ZMod 2) _ _ _ injective_module_zmod2

/-- The $n$-th singular homology object $H_n(X; \mathbb{Z}/2\mathbb{Z})$ in
`ModuleCat.{0} (ZMod 2)` of a topological space $X : \mathrm{TopCat}.\{0\}$. -/
abbrev modTwoHomologyObj (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).obj X

/-- Underlying `(ZMod 2)`-vector space $H_n(X; \mathbb{Z}/2\mathbb{Z})$ of `X.modTwoHomologyObj n`.
-/
abbrev modTwoHomology (X : TopCat.{0}) (n : ℕ) : Type := X.modTwoHomologyObj n

/-- Externally graded mod-$2$ singular homology module
$H_*(X; \mathbb{Z}/2\mathbb{Z}) = \bigoplus_{n \in \mathbb{N}} H_n(X; \mathbb{Z}/2\mathbb{Z})$. -/
abbrev ModTwoHomology (X : TopCat.{0}) : Type := ⨁ n : ℕ, X.modTwoHomology n

/-- Homogeneous degree-$n$ `(ZMod 2)`-submodule of `X.ModTwoHomology`. -/
def modTwoHomologyPiece (X : TopCat.{0}) (n : ℕ) : Submodule (ZMod 2) X.ModTwoHomology :=
  DirectSum.summand (ZMod 2) X.modTwoHomology n

/-- Membership characterization for `X.modTwoHomologyPiece n`. -/
@[simp, grind =] theorem mem_modTwoHomologyPiece_iff {X : TopCat.{0}} {n : ℕ}
    {z : X.ModTwoHomology} :
    z ∈ X.modTwoHomologyPiece n ↔
      ∃ c : X.modTwoHomology n, DirectSum.of X.modTwoHomology n c = z :=
  DirectSum.mem_summand

/-- Every homogeneous generator `DirectSum.of X.modTwoHomology n c` lies in
`X.modTwoHomologyPiece n`. -/
theorem of_mem_modTwoHomologyPiece (X : TopCat.{0}) (n : ℕ) (c : X.modTwoHomology n) :
    DirectSum.of X.modTwoHomology n c ∈ X.modTwoHomologyPiece n :=
  DirectSum.of_mem_summand n c

/-- Canonical `(ZMod 2)`-linear equivalence identifying `X.modTwoHomology n` with
`X.modTwoHomologyPiece n`. -/
def modTwoHomologyPieceEquiv (X : TopCat.{0}) (n : ℕ) :
    X.modTwoHomology n ≃ₗ[ZMod 2] X.modTwoHomologyPiece n :=
  LinearEquiv.ofLinearMap
    ((DirectSum.lof (ZMod 2) ℕ X.modTwoHomology n).codRestrict
      (X.modTwoHomologyPiece n) (of_mem_modTwoHomologyPiece X n))
    ((DirectSum.component (ZMod 2) ℕ X.modTwoHomology n).comp
      (X.modTwoHomologyPiece n).subtype)
    (LinearMap.ext fun ⟨_, hz⟩ ↦ Subtype.ext <| by
      obtain ⟨c, rfl⟩ := mem_modTwoHomologyPiece_iff.mp hz
      change DirectSum.of X.modTwoHomology n (DirectSum.of X.modTwoHomology n c n) =
        DirectSum.of X.modTwoHomology n c
      rw [DirectSum.of_eq_same])
    (LinearMap.ext fun c ↦ DirectSum.of_eq_same n c)

/-- Covariant pushforward $f_* \colon H_*(X; \mathbb{Z}/2\mathbb{Z}) \to H_*(Y;
\mathbb{Z}/2\mathbb{Z})$ induced by a continuous map $f \colon X \to Y$. -/
def modTwoHomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    X.ModTwoHomology →ₗ[ZMod 2] Y.ModTwoHomology :=
  DirectSum.lmap fun n ↦
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map f).hom

/-- Evaluation of `modTwoHomologyMap f` on `DirectSum.of X.modTwoHomology n c`. -/
@[simp, grind =] theorem modTwoHomologyMap_of {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : X.modTwoHomology n) :
    modTwoHomologyMap f (DirectSum.of X.modTwoHomology n c) =
      DirectSum.of Y.modTwoHomology n
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).map f) c) :=
  DirectSum.lmap_lof (R := ZMod 2)
    (fun m ↦ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map f).hom) n c

/-- Identity functoriality of `modTwoHomologyMap`. -/
@[simp] theorem modTwoHomologyMap_id (X : TopCat.{0}) :
    modTwoHomologyMap (𝟙 X) = LinearMap.id := by
  refine DirectSum.linearMap_ext (ZMod 2) fun n ↦ LinearMap.ext fun c ↦ ?_
  change modTwoHomologyMap (𝟙 X) (DirectSum.of X.modTwoHomology n c) =
    DirectSum.of X.modTwoHomology n c
  simp

/-- Composition functoriality `(f ≫ g)_* = g_* ∘ f_*` of `modTwoHomologyMap`. -/
theorem modTwoHomologyMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    modTwoHomologyMap (f ≫ g) = (modTwoHomologyMap g).comp (modTwoHomologyMap f) := by
  refine DirectSum.linearMap_ext (ZMod 2) fun n ↦ LinearMap.ext fun c ↦ ?_
  change modTwoHomologyMap (f ≫ g) (DirectSum.of X.modTwoHomology n c) =
    modTwoHomologyMap g (modTwoHomologyMap f (DirectSum.of X.modTwoHomology n c))
  simp

/-- Degree-$0$ homology class $[x]_0 \in H_0(X; \mathbb{Z}/2\mathbb{Z})$ of a point $x \in X$. -/
def modTwoPointClassZero {X : TopCat.{0}} (x : X) : X.modTwoHomology 0 :=
  TauCeti.singularHomology₀Section (ModuleCat.of (ZMod 2) (ZMod 2)) x (1 : ZMod 2)

/-- Homogeneous degree-$0$ point class $[x] \in H_*(X; \mathbb{Z}/2\mathbb{Z})$ of $x \in X$. -/
def modTwoPointClass {X : TopCat.{0}} (x : X) : X.ModTwoHomology :=
  DirectSum.of X.modTwoHomology 0 (modTwoPointClassZero x)

/-- `modTwoPointClass x` lies in `X.modTwoHomologyPiece 0`. -/
theorem modTwoPointClass_mem_piece_zero {X : TopCat.{0}} (x : X) :
    modTwoPointClass x ∈ X.modTwoHomologyPiece 0 :=
  of_mem_modTwoHomologyPiece X 0 (modTwoPointClassZero x)

/-- Pushforward sends `[x]` to `[f x]`. -/
@[simp, grind =] theorem modTwoHomologyMap_pointClass {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    modTwoHomologyMap f (modTwoPointClass x) = modTwoPointClass (f x) := by
  rw [modTwoPointClass, modTwoHomologyMap_of, modTwoPointClass, modTwoPointClassZero,
    modTwoPointClassZero]
  exact congrArg (DirectSum.of Y.modTwoHomology 0)
    (ConcreteCategory.congr_hom
      (TauCeti.singularHomology₀Section_naturality (ModuleCat.of (ZMod 2) (ZMod 2)) f x) 1)

/-- Universal-coefficient linear equivalence
$H^n(X; \mathbb{Z}/2\mathbb{Z}) \simeq_{\mathbb{Z}/2\mathbb{Z}}
\mathrm{Hom}_{\mathbb{Z}/2\mathbb{Z}}(H_n(X; \mathbb{Z}/2\mathbb{Z}), \mathbb{Z}/2\mathbb{Z})$. -/
@[expose] def modTwoKroneckerEquiv (X : TopCat.{0}) (n : ℕ) :
    X.modTwoCohomology n ≃ₗ[ZMod 2] (X.modTwoHomology n →ₗ[ZMod 2] ZMod 2) :=
  (@TopCat.singularKroneckerEquiv _ _ _ _
    (ModuleCat.of (ZMod 2) (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2))
    X (ZMod 2) _ _ injective_moduleCat_zmod2 n).trans ModuleCat.homLinearEquiv

/-- Bilinear Kronecker pairing
$\langle -, - \rangle_{X, n} \colon H^n(X; \mathbb{Z}/2\mathbb{Z}) \to
H_n(X; \mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}/2\mathbb{Z}$. -/
@[expose] def modTwoKronecker (X : TopCat.{0}) (n : ℕ) :
    X.modTwoCohomology n →ₗ[ZMod 2] X.modTwoHomology n →ₗ[ZMod 2] ZMod 2 :=
  (X.modTwoKroneckerEquiv n).toLinearMap

/-- Definitional agreement between `modTwoKronecker` and `modTwoKroneckerEquiv`. -/
@[simp, grind =] lemma modTwoKroneckerEquiv_apply (X : TopCat.{0}) (n : ℕ)
    (α : X.modTwoCohomology n) :
    X.modTwoKroneckerEquiv n α = X.modTwoKronecker n α := rfl

private lemma modTwoKronecker_apply_eq (X : TopCat.{0}) (n : ℕ)
    (α : X.modTwoCohomology n) (z : X.modTwoHomology n) :
    X.modTwoKronecker n α z = (X.singularKronecker (ZMod 2) n α) z := by
  let _ := injective_moduleCat_zmod2
  simp [modTwoKronecker, modTwoKroneckerEquiv]
  rfl

/-- Total graded Kronecker pairing $H^*(X; \mathbb{Z}/2\mathbb{Z}) \times H_*(X;
\mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}/2\mathbb{Z}$. -/
def modTwoTotalKronecker (X : TopCat.{0}) :
    X.ModTwoCohomologyRing →ₗ[ZMod 2] X.ModTwoHomology →ₗ[ZMod 2] ZMod 2 :=
  DirectSum.toModule (ZMod 2) ℕ (X.ModTwoHomology →ₗ[ZMod 2] ZMod 2) fun n ↦
    LinearMap.lcomp (ZMod 2) (ZMod 2)
      (DirectSum.component (ZMod 2) ℕ (fun m ↦ X.modTwoHomology m) n) ∘ₗ X.modTwoKronecker n

/-- Evaluation of `modTwoTotalKronecker` on homogeneous classes in degrees `m` and `n`. -/
@[simp, grind =] theorem modTwoTotalKronecker_of_of (X : TopCat.{0}) (m n : ℕ)
    (α : X.modTwoCohomology m) (z : X.modTwoHomology n) :
    X.modTwoTotalKronecker (DirectSum.of X.modTwoCohomology m α)
        (DirectSum.of X.modTwoHomology n z) =
      if h : m = n then X.modTwoKronecker m α (h ▸ z) else 0 := by
  have hlof : DirectSum.of X.modTwoCohomology m α =
      DirectSum.lof (ZMod 2) ℕ (fun k ↦ X.modTwoCohomology k) m α := rfl
  have hlofz : DirectSum.of X.modTwoHomology n z =
      DirectSum.lof (ZMod 2) ℕ (fun k ↦ X.modTwoHomology k) n z := rfl
  rw [hlof, hlofz, modTwoTotalKronecker, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, DirectSum.component.of]
  rcases Decidable.eq_or_ne m n with rfl | hne
  · simp
  · simp [hne, Ne.symm hne]

/-- Naturality $\langle f^*\alpha, z \rangle = \langle \alpha, f_* z \rangle$ of `modTwoKronecker`.
-/
theorem modTwoKronecker_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (α : Y.modTwoCohomology n) (z : X.modTwoHomology n) :
    X.modTwoKronecker n (TopCat.singularCohomologyMap f n α) z =
      Y.modTwoKronecker n α
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).map f) z) := by
  rw [modTwoKronecker_apply_eq, modTwoKronecker_apply_eq,
    TopCat.singularKronecker_naturality f (ZMod 2) n α]
  rfl

/-- Evaluating the unit cohomology class `X.singularCohomologyOne (ZMod 2)` on any point class
`modTwoPointClassZero x` yields `1 : ZMod 2`. -/
@[simp, grind =] theorem modTwoKronecker_zero_one_pointClass {X : TopCat.{0}} (x : X) :
    X.modTwoKronecker 0 (X.singularCohomologyOne (ZMod 2)) (modTwoPointClassZero x) = 1 := by
  rw [modTwoKronecker_apply_eq, modTwoPointClassZero]
  let ι : TopCat.of PUnit.{1} ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
  have h1 : TopCat.singularCohomologyMap ι 0 (X.singularCohomologyOne (ZMod 2)) =
      (TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2) := by
    have hring := map_one (TopCat.singularCohomologyRingMap (ZMod 2) ι)
    have hcomp := congrArg (fun w : (TopCat.of PUnit.{1}).ModTwoCohomologyRing ↦ w 0) hring
    simp only [TopCat.singularCohomologyRing_one, TopCat.singularCohomologyRingMap_of,
      DirectSum.of_eq_same] at hcomp
    exact hcomp
  have hcomp :
      TauCeti.singularHomology₀Section (ModuleCat.of (ZMod 2) (ZMod 2)) x ≫
          X.singularKronecker (ZMod 2) 0 (X.singularCohomologyOne (ZMod 2)) =
        TauCeti.singularHomology₀Section (ModuleCat.of (ZMod 2) (ZMod 2)) PUnit.unit ≫
          (TopCat.of PUnit.{1}).singularKronecker (ZMod 2) 0
            ((TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2)) := by
    change TauCeti.singularHomology₀Section (ModuleCat.of (ZMod 2) (ZMod 2)) (ι PUnit.unit) ≫
        X.singularKronecker (ZMod 2) 0 (X.singularCohomologyOne (ZMod 2)) = _
    rw [← TauCeti.singularHomology₀Section_naturality (ModuleCat.of (ZMod 2) (ZMod 2)) ι PUnit.unit,
      Category.assoc]
    exact congrArg (_ ≫ ·)
      ((TopCat.singularKronecker_naturality ι (ZMod 2) 0
        (X.singularCohomologyOne (ZMod 2))).symm.trans
        (congrArg ((TopCat.of PUnit.{1}).singularKronecker (ZMod 2) 0) h1))
  have hev := ConcreteCategory.congr_hom hcomp 1
  simp only [CategoryTheory.comp_apply] at hev
  rw [hev]
  have hpt : (TopCat.of PUnit.{1}).singularKronecker (ZMod 2) 0
      ((TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2))
      (TauCeti.singularHomology₀Section (ModuleCat.of (ZMod 2) (ZMod 2))
        (PUnit.unit : TopCat.of PUnit.{1}) 1) ≠ 0 := by
    intro h0
    have hfn : (TopCat.of PUnit.{1}).singularKronecker (ZMod 2) 0
        ((TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2)) = 0 := by
      ext w
      have hw := TauCeti.singularHomology₀_eq_smul_singularHomology₀Section
        (PUnit.unit : TopCat.of PUnit.{1}) w
      rw [hw, map_smul, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact smul_eq_zero_of_right _ h0
    let _ := injective_moduleCat_zmod2
    have hone_zero : (TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2) = 0 :=
      ((TopCat.of PUnit.{1}).singularKroneckerEquiv (ZMod 2) 0).injective (by simp [hfn])
    have hring_one : (1 : (TopCat.of PUnit.{1}).ModTwoCohomologyRing) = 0 := by
      rw [TopCat.modTwoCohomologyRing_one, hone_zero, map_zero]
    have := TopCat.nontrivial_modTwoCohomologyRing_punit
    exact one_ne_zero hring_one
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) _ with hc | hc
  · exact absurd hc hpt
  · exact hc

/-- Kronecker point-separation on $H_n(X; \mathbb{Z}/2\mathbb{Z})$: if
$\langle \alpha, z_1 \rangle_{X, n} = \langle \alpha, z_2 \rangle_{X, n}$ for all
$\alpha \in H^n(X; \mathbb{Z}/2\mathbb{Z})$, then $z_1 = z_2$. -/
theorem eq_of_forall_modTwoKronecker_eq {X : TopCat.{0}} {n : ℕ} {z₁ z₂ : X.modTwoHomology n}
    (h : ∀ α : X.modTwoCohomology n, X.modTwoKronecker n α z₁ = X.modTwoKronecker n α z₂) :
    z₁ = z₂ := by
  by_contra hne
  have hsub : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  let ι₀ : ZMod 2 →ₗ[ZMod 2] X.modTwoHomology n := LinearMap.id.smulRight (z₁ - z₂)
  have hι₀ : Function.Injective ι₀ := fun c₁ c₂ hc ↦ by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c₁ with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c₂ with rfl | rfl
    · rfl
    · simp only [ι₀, LinearMap.smulRight_apply, LinearMap.id_apply, zero_smul, one_smul] at hc
      exact (hsub hc.symm).elim
    · simp only [ι₀, LinearMap.smulRight_apply, LinearMap.id_apply, zero_smul, one_smul] at hc
      exact (hsub hc).elim
    · rfl
  obtain ⟨f, hf⟩ := @Module.Injective.out (ZMod 2) _ (ZMod 2) _ _ injective_module_zmod2
    _ _ _ _ _ _ ι₀ hι₀ LinearMap.id
  let α := (X.modTwoKroneckerEquiv n).symm f
  have hα : X.modTwoKronecker n α = f := (X.modTwoKroneckerEquiv n).apply_symm_apply f
  have h0 : f (z₁ - z₂) = 0 := by rw [← hα, map_sub, h α, sub_self]
  have h1 : f (z₁ - z₂) = 1 := by simpa [ι₀] using hf 1
  exact one_ne_zero (h1.symm.trans h0)

/-- Graded `(ZMod 2)`-linear Steenrod module `GradedSqModule X.modTwoCohomology` associated to
additive `SteenrodSquares X.modTwoCohomology`. -/
@[expose] def modTwoGradedSqModule (X : TopCat.{0})
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology] :
    AlgebraicTopology.GradedSqModule X.modTwoCohomology where
  sq a n :=
    { toFun := AlgebraicTopology.SteenrodSquares.sq a n
      map_add' := map_add (AlgebraicTopology.SteenrodSquares.sq a n)
      map_smul' c x := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> simp }

/-- Evaluation of `(X.modTwoGradedSqModule).sq a n` agrees with `SteenrodSquares.sq a n`. -/
@[simp, grind =] theorem modTwoGradedSqModule_sq_apply (X : TopCat.{0})
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology] (a n : ℕ)
    (α : X.modTwoCohomology n) :
    (X.modTwoGradedSqModule).sq a n α = AlgebraicTopology.SteenrodSquares.sq a n α := rfl

/-- Predicate stating that downward operations `DualSteenrodOps (ZMod 2) X.ModTwoHomology` are
Kronecker-dual to graded Steenrod squares `SteenrodSquares X.modTwoCohomology`. -/
def IsKroneckerDualSteenrod (X : TopCat.{0})
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology] : Prop :=
  (∀ {r n : ℕ} (_ : n < r) (z : X.modTwoHomology n),
    AlgebraicTopology.steenrodP (R := ZMod 2) r (DirectSum.of X.modTwoHomology n z) = 0) ∧
  (∀ {r n : ℕ} (_ : r ≤ n) (z : X.modTwoHomology n),
    AlgebraicTopology.steenrodP (R := ZMod 2) r (DirectSum.of X.modTwoHomology n z) ∈
      X.modTwoHomologyPiece (n - r)) ∧
  (∀ (r m : ℕ) (α : X.modTwoCohomology m) (z : X.modTwoHomology (m + r)),
    X.modTwoKronecker (m + r) (AlgebraicTopology.SteenrodSquares.sq r m α) z =
      X.modTwoKronecker m α
        (AlgebraicTopology.steenrodP (R := ZMod 2) r
          (DirectSum.of X.modTwoHomology (m + r) z) m))

/-- Unbundled characterization of `TopCat.IsKroneckerDualSteenrod`. -/
@[grind =] theorem isKroneckerDualSteenrod_iff (X : TopCat.{0})
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology] :
    IsKroneckerDualSteenrod X ↔
      (∀ {r n : ℕ} (_ : n < r) (z : X.modTwoHomology n),
        AlgebraicTopology.steenrodP (R := ZMod 2) r (DirectSum.of X.modTwoHomology n z) = 0) ∧
      (∀ {r n : ℕ} (_ : r ≤ n) (z : X.modTwoHomology n),
        AlgebraicTopology.steenrodP (R := ZMod 2) r (DirectSum.of X.modTwoHomology n z) ∈
          X.modTwoHomologyPiece (n - r)) ∧
      (∀ (r m : ℕ) (α : X.modTwoCohomology m) (z : X.modTwoHomology (m + r)),
        X.modTwoKronecker (m + r) (AlgebraicTopology.SteenrodSquares.sq r m α) z =
          X.modTwoKronecker m α
            (AlgebraicTopology.steenrodP (R := ZMod 2) r
              (DirectSum.of X.modTwoHomology (m + r) z) m)) :=
  Iff.rfl

namespace IsKroneckerDualSteenrod

/-- Vanishing on homogeneous homology classes of degree $n < r$. -/
theorem eq_zero_of_lt {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X) {r n : ℕ} (h : n < r) (z : X.modTwoHomology n) :
    AlgebraicTopology.steenrodP (R := ZMod 2) r (DirectSum.of X.modTwoHomology n z) = 0 :=
  hd.1 h z

/-- Degree shift: homogeneous classes of degree $n \ge r$ map into degree $n - r$. -/
theorem mem_piece_sub {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X) {r n : ℕ} (h : r ≤ n) (z : X.modTwoHomology n) :
    AlgebraicTopology.steenrodP (R := ZMod 2) r (DirectSum.of X.modTwoHomology n z) ∈
      X.modTwoHomologyPiece (n - r) :=
  hd.2.1 h z

/-- Kronecker adjointness $\langle \mathrm{Sq}^r_m(\alpha), z \rangle_{X, m+r} =
\langle \alpha, (P_r(\iota_{m+r}(z)))_m \rangle_{X, m}$. -/
theorem kronecker_sq {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X) (r m : ℕ) (α : X.modTwoCohomology m)
    (z : X.modTwoHomology (m + r)) :
    X.modTwoKronecker (m + r) (AlgebraicTopology.SteenrodSquares.sq r m α) z =
      X.modTwoKronecker m α
        (AlgebraicTopology.steenrodP (R := ZMod 2) r
          (DirectSum.of X.modTwoHomology (m + r) z) m) :=
  hd.2.2 r m α z

/-- Uniqueness of Kronecker-dual downward Steenrod operations on `X.ModTwoHomology`. -/
theorem eq_of_isKroneckerDualSteenrod {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    {ops₁ ops₂ : AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (h₁ : @IsKroneckerDualSteenrod X _ ops₁) (h₂ : @IsKroneckerDualSteenrod X _ ops₂) :
    ops₁ = ops₂ := by
  suffices hP : ∀ r : ℕ,
      @AlgebraicTopology.steenrodP (ZMod 2) X.ModTwoHomology _ _ _ ops₁ r =
        @AlgebraicTopology.steenrodP (ZMod 2) X.ModTwoHomology _ _ _ ops₂ r by
    cases ops₁; cases ops₂; congr; funext r; exact hP r
  intro r
  refine DirectSum.linearMap_ext (ZMod 2) fun n ↦ LinearMap.ext fun z ↦ ?_
  let P₁ := @AlgebraicTopology.steenrodP (ZMod 2) X.ModTwoHomology _ _ _ ops₁ r
  let P₂ := @AlgebraicTopology.steenrodP (ZMod 2) X.ModTwoHomology _ _ _ ops₂ r
  change P₁ (DirectSum.of X.modTwoHomology n z) = P₂ (DirectSum.of X.modTwoHomology n z)
  by_cases hlt : n < r
  · exact (@IsKroneckerDualSteenrod.eq_zero_of_lt X _ ops₁ h₁ r n hlt z).trans
      (@IsKroneckerDualSteenrod.eq_zero_of_lt X _ ops₂ h₂ r n hlt z).symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, (Nat.sub_add_cancel (Nat.not_lt.mp hlt)).symm⟩
    have hm₁ := @IsKroneckerDualSteenrod.mem_piece_sub X _ ops₁ h₁ r (m + r)
      (Nat.le_add_left r m) z
    have hm₂ := @IsKroneckerDualSteenrod.mem_piece_sub X _ ops₂ h₂ r (m + r)
      (Nat.le_add_left r m) z
    rw [Nat.add_sub_cancel] at hm₁ hm₂
    obtain ⟨c₁, hc₁⟩ := mem_modTwoHomologyPiece_iff.mp hm₁
    obtain ⟨c₂, hc₂⟩ := mem_modTwoHomologyPiece_iff.mp hm₂
    change DirectSum.of X.modTwoHomology m c₁ = P₁ (DirectSum.of X.modTwoHomology (m + r) z) at hc₁
    change DirectSum.of X.modTwoHomology m c₂ = P₂ (DirectSum.of X.modTwoHomology (m + r) z) at hc₂
    rw [← hc₁, ← hc₂]; congr 1
    refine eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
    have hk₁ := @IsKroneckerDualSteenrod.kronecker_sq X _ ops₁ h₁ r m α z
    have hk₂ := @IsKroneckerDualSteenrod.kronecker_sq X _ ops₂ h₂ r m α z
    change _ = X.modTwoKronecker m α (P₁ (DirectSum.of X.modTwoHomology (m + r) z) m) at hk₁
    change _ = X.modTwoKronecker m α (P₂ (DirectSum.of X.modTwoHomology (m + r) z) m) at hk₂
    have heq := hk₁.symm.trans hk₂
    rwa [← hc₁, DirectSum.of_eq_same, ← hc₂, DirectSum.of_eq_same] at heq

/-- If $\mathrm{Sq}^0 = \mathrm{id}$, then any Kronecker-dual family makes `X.ModTwoHomology` an
`IsDualSteenrodModule`. -/
theorem isDualSteenrodModule {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X)
    (hsq0 : ∀ (n : ℕ) (a : X.modTwoCohomology n),
      AlgebraicTopology.SteenrodSquares.sq 0 n a = a) :
    AlgebraicTopology.IsDualSteenrodModule (ZMod 2) X.ModTwoHomology where
  steenrodP_zero := by
    refine DirectSum.linearMap_ext (ZMod 2) fun n ↦ LinearMap.ext fun z ↦ ?_
    change AlgebraicTopology.steenrodP (R := ZMod 2) 0 (DirectSum.of X.modTwoHomology n z) =
      DirectSum.of X.modTwoHomology n z
    have hmem := hd.mem_piece_sub (Nat.zero_le n) z
    rw [Nat.sub_zero] at hmem
    obtain ⟨c, hc⟩ := mem_modTwoHomologyPiece_iff.mp hmem
    rw [← hc]; congr 1
    refine eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
    have hk := hd.kronecker_sq 0 n α z
    change X.modTwoKronecker n (AlgebraicTopology.SteenrodSquares.sq 0 n α) z =
      X.modTwoKronecker n α
        (AlgebraicTopology.steenrodP (R := ZMod 2) 0 (DirectSum.of X.modTwoHomology n z) n) at hk
    rw [hsq0, ← hc, DirectSum.of_eq_same] at hk
    exact hk.symm
  exists_steenrodP_eq_zero z := by
    classical
    refine ⟨z.support.sup id + 1, fun j hj ↦ ?_⟩
    rw [← DirectSum.sum_support_of z, map_sum]
    refine Finset.sum_eq_zero fun n hn ↦ hd.eq_zero_of_lt ?_ (z n)
    have hnle : n ≤ z.support.sup id := Finset.le_sup (f := id) hn
    omega

/-- Degree-$0$ classes in `X.modTwoHomologyPiece 0` are annihilated by `steenrodP r` for all
$r > 0$. -/
theorem steenrodP_mem_piece_zero_eq_zero {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X) {z : X.ModTwoHomology}
    (hz : z ∈ X.modTwoHomologyPiece 0) {r : ℕ} (hr : 0 < r) :
    AlgebraicTopology.steenrodP (R := ZMod 2) r z = 0 := by
  obtain ⟨c, rfl⟩ := mem_modTwoHomologyPiece_iff.mp hz
  exact hd.eq_zero_of_lt hr c

/-- Homological Steenrod unstability: if $\mathrm{Sq}^r_m = 0$ for $m < r$ and $z \in
H_n(X; \mathbb{Z}/2\mathbb{Z})$ with $2 r > n$, then $P_r(z) = 0$. -/
theorem steenrodP_eq_zero_of_two_mul_gt {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X)
    (hunst : ∀ {r m : ℕ}, m < r → ∀ a : X.modTwoCohomology m,
      AlgebraicTopology.SteenrodSquares.sq r m a = 0)
    {r n : ℕ} (h2r : n < 2 * r) {z : X.ModTwoHomology} (hz : z ∈ X.modTwoHomologyPiece n) :
    AlgebraicTopology.steenrodP (R := ZMod 2) r z = 0 := by
  obtain ⟨c, rfl⟩ := mem_modTwoHomologyPiece_iff.mp hz
  by_cases hlt : n < r
  · exact hd.eq_zero_of_lt hlt c
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, (Nat.sub_add_cancel (Nat.not_lt.mp hlt)).symm⟩
    have hmem := hd.mem_piece_sub (Nat.le_add_left r m) c
    rw [Nat.add_sub_cancel] at hmem
    obtain ⟨w, hw⟩ := mem_modTwoHomologyPiece_iff.mp hmem
    rw [← hw]
    suffices hw0 : w = 0 by rw [hw0, map_zero]
    refine eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
    rw [map_zero]
    have hk := hd.kronecker_sq r m α c
    rw [hunst (by omega : m < r), map_zero, LinearMap.zero_apply, ← hw, DirectSum.of_eq_same] at hk
    exact hk.symm

/-- Total Kronecker adjointness $\langle \mathrm{Sq}^r(\alpha), z \rangle = \langle \alpha, P_r(z)
\rangle$ for any $\alpha \in H^m(X; \mathbb{Z}/2\mathbb{Z})$ and $z \in H_*(X;
\mathbb{Z}/2\mathbb{Z})$. -/
theorem totalKronecker_sq {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X) (r m : ℕ) (α : X.modTwoCohomology m) (z : X.ModTwoHomology) :
    X.modTwoTotalKronecker
        (DirectSum.of X.modTwoCohomology (m + r) (AlgebraicTopology.SteenrodSquares.sq r m α)) z =
      X.modTwoTotalKronecker (DirectSum.of X.modTwoCohomology m α)
        (AlgebraicTopology.steenrodP (R := ZMod 2) r z) := by
  let L₁ : X.ModTwoHomology →ₗ[ZMod 2] ZMod 2 :=
    X.modTwoTotalKronecker
      (DirectSum.of X.modTwoCohomology (m + r) (AlgebraicTopology.SteenrodSquares.sq r m α))
  let L₂ : X.ModTwoHomology →ₗ[ZMod 2] ZMod 2 :=
    (X.modTwoTotalKronecker (DirectSum.of X.modTwoCohomology m α)).comp
      (AlgebraicTopology.steenrodP (R := ZMod 2) r)
  suffices hL : L₁ = L₂ from LinearMap.congr_fun hL z
  refine DirectSum.linearMap_ext (ZMod 2) fun n ↦ LinearMap.ext fun c ↦ ?_
  change L₁ (DirectSum.of X.modTwoHomology n c) = L₂ (DirectSum.of X.modTwoHomology n c)
  dsimp [L₁, L₂]
  rw [modTwoTotalKronecker_of_of]
  by_cases hmn : m + r = n
  · subst hmn
    simp only [↓reduceDIte]
    rw [hd.kronecker_sq r m α c]
    have hmem := hd.mem_piece_sub (Nat.le_add_left r m) c
    rw [Nat.add_sub_cancel] at hmem
    obtain ⟨w, hw⟩ := mem_modTwoHomologyPiece_iff.mp hmem
    rw [← hw, DirectSum.of_eq_same, modTwoTotalKronecker_of_of]
    simp
  · simp only [hmn, ↓reduceDIte]
    by_cases hlt : n < r
    · rw [hd.eq_zero_of_lt hlt c, map_zero]
    · obtain ⟨w, hw⟩ := mem_modTwoHomologyPiece_iff.mp (hd.mem_piece_sub (Nat.not_lt.mp hlt) c)
      rw [← hw, modTwoTotalKronecker_of_of]
      have hne : m ≠ n - r := by omega
      simp [hne]

/-- If `(X.modTwoGradedSqModule).SatisfiesGradedAdem` holds, then any Kronecker-dual downward
family `steenrodP` satisfies `SatisfiesOppositeAdemRelations`. -/
theorem satisfiesOppositeAdemRelations {X : TopCat.{0}}
    [AlgebraicTopology.SteenrodSquares X.modTwoCohomology]
    [AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology]
    (hd : IsKroneckerDualSteenrod X)
    (hAdem : X.modTwoGradedSqModule.SatisfiesGradedAdem) :
    AlgebraicTopology.SatisfiesOppositeAdemRelations
      (fun r ↦ (AlgebraicTopology.steenrodP (R := ZMod 2) (M := X.ModTwoHomology) r :
        Module.End (ZMod 2) X.ModTwoHomology)) := by
  have hsq0 : ∀ (n : ℕ) (a : X.modTwoCohomology n),
      AlgebraicTopology.SteenrodSquares.sq 0 n a = a := fun n a ↦
    LinearMap.congr_fun (hAdem.sq_zero n) a
  have hMod := hd.isDualSteenrodModule hsq0
  refine ⟨hMod.steenrodP_zero, fun a b ha hab ↦ ?_⟩
  refine LinearMap.ext fun z ↦ DirectSum.ext fun m ↦ ?_
  refine eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
  have heval (w : X.ModTwoHomology) :
      X.modTwoKronecker m α (w m) =
        X.modTwoTotalKronecker (DirectSum.of X.modTwoCohomology m α) w := by
    induction w using DirectSum.induction_on with
    | zero => simp
    | of k c =>
      rw [modTwoTotalKronecker_of_of]
      by_cases hmk : m = k
      · subst hmk; simp
      · rw [DirectSum.of_eq_of_ne _ _ _ hmk, map_zero]; simp [hmk]
    | add x y hx hy =>
      rw [DirectSum.add_apply, map_add, map_add, hx, hy]
  have hadem_α := LinearMap.congr_fun (hAdem.adem ha hab m) α
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at hadem_α
  dsimp only
  conv_lhs => rw [heval]
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply,
    ← hd.totalKronecker_sq b m α,
    ← hd.totalKronecker_sq a (m + b) (AlgebraicTopology.SteenrodSquares.sq b m α) z]
  change X.modTwoTotalKronecker
      (DirectSum.of X.modTwoCohomology ((m + b) + a)
        ((X.modTwoGradedSqModule).sq a (m + b) ((X.modTwoGradedSqModule).sq b m α))) z = _
  rw [hadem_α, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    DirectSum.sum_apply, map_sum]
  conv_rhs => rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast_target {n₁ m₁ m₂ : ℕ} (hm_eq : m₁ = m₂)
      (f : X.modTwoCohomology n₁ →ₗ[ZMod 2] X.modTwoCohomology m₁) (x : X.modTwoCohomology n₁) :
      DirectSum.of X.modTwoCohomology m₂
        (AlgebraicTopology.GradedSqModule.castTarget hm_eq f x) =
      DirectSum.of X.modTwoCohomology m₁ (f x) := by
    cases hm_eq; rfl
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (AlgebraicTopology.ademCoeff a b j) with hc | hc
  · simp [hc]
  · simp only [hc, one_smul, ZMod.val_one, Nat.cast_one, one_mul, hcast_target]
    change X.modTwoTotalKronecker
        (DirectSum.of X.modTwoCohomology ((m + j.val) + (a + b - j.val))
          (AlgebraicTopology.SteenrodSquares.sq (a + b - j.val) (m + j.val)
            (AlgebraicTopology.SteenrodSquares.sq j.val m α))) z =
      X.modTwoKronecker m α
        (AlgebraicTopology.steenrodP j.val (AlgebraicTopology.steenrodP (a + b - j.val) z) m)
    rw [hd.totalKronecker_sq (a + b - j.val) (m + j.val), hd.totalKronecker_sq j.val m, ← heval]

end IsKroneckerDualSteenrod

/-! ### Part 3: Base Case and Hypothesis-Sharpness Counterexample (under standard Lean axioms) on a
  Point -/

/-- For any one-point space $X$ (`[Unique X]`), $H_0(X; \mathbb{Z}/2\mathbb{Z})$ is nontrivial. -/
theorem nontrivial_modTwoHomology_of_unique (X : TopCat.{0}) [Unique X] :
    Nontrivial (X.modTwoHomology 0) :=
  ⟨⟨modTwoPointClassZero default, 0, fun h ↦ by
    have := modTwoKronecker_zero_one_pointClass (default : X)
    rw [h, map_zero] at this
    exact one_ne_zero this.symm⟩⟩

/-- For any one-point space $X$ (`[Unique X]`) and $n > 0$, $H_n(X; \mathbb{Z}/2\mathbb{Z})$ is a
subsingleton. -/
theorem subsingleton_modTwoHomology_of_unique_of_pos (X : TopCat.{0}) [Unique X] {n : ℕ}
    (hn : 0 < n) : Subsingleton (X.modTwoHomology n) := by
  refine ⟨fun z₁ z₂ ↦ eq_of_forall_modTwoKronecker_eq fun α ↦ ?_⟩
  have hsub : Subsingleton (X.modTwoCohomology n) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_point (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2)) X (Nat.ne_of_gt hn))
  rw [Subsingleton.elim α 0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Standard Lean axioms Steenrod square structure on `(TopCat.of PUnit).modTwoCohomology`
  ($\mathrm{Sq}^0
= \mathrm{id}$, $\mathrm{Sq}^r = 0$ for $r \ge 1$). -/
@[instance_reducible] def punitModTwoSteenrodSquares :
    AlgebraicTopology.SteenrodSquares (TopCat.of PUnit.{1}).modTwoCohomology where
  sq i _ := if h : i = 0 then
      { toFun a := h ▸ a
        map_zero' := by subst h; rfl
        map_add' _ _ := by subst h; rfl }
    else 0

private lemma punitModTwoSteenrodSquares_zero (n : ℕ)
    (a : (TopCat.of PUnit.{1}).modTwoCohomology n) :
    punitModTwoSteenrodSquares.sq 0 n a = a := rfl

private lemma punitModTwoSteenrodSquares_of_ne_zero {i : ℕ} (hi : i ≠ 0) (n : ℕ)
    (a : (TopCat.of PUnit.{1}).modTwoCohomology n) :
    punitModTwoSteenrodSquares.sq i n a = 0 := by
  change (if h : i = 0 then _ else (0 : (TopCat.of PUnit.{1}).modTwoCohomology n →+ _)) a = 0
  rw [dite_eq_right_of_eq_false (eq_false hi)]
  rfl

/-- Base case (under standard Lean axioms): `(TopCat.of PUnit).modTwoCohomology` under
  `punitModTwoSteenrodSquares`
satisfies `IsSteenrodAlgebra`. -/
theorem isSteenrodAlgebra_punitModTwoSteenrodSquares :
    @AlgebraicTopology.IsSteenrodAlgebra (TopCat.of PUnit.{1}).modTwoCohomology _ _
      punitModTwoSteenrodSquares := by
  let _ := punitModTwoSteenrodSquares
  refine
    { sq_zero := punitModTwoSteenrodSquares_zero
      sq_self p x := ?_
      sq_of_gt {p i} x hp := punitModTwoSteenrodSquares_of_ne_zero (by omega) p x
      sq_mul p q k x y := ?_ }
  · rcases eq_or_ne p 0 with rfl | hp
    · change x = GradedMonoid.GMul.mul x x
      let u : (TopCat.of PUnit.{1}).ModTwoCohomologyRing :=
        DirectSum.of (TopCat.of PUnit.{1}).modTwoCohomology 0 x
      have hu : u = u * u := by
        apply TopCat.modTwoCohomologyRingPUnitAlgEquiv.injective
        rw [map_mul]
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1)
          (TopCat.modTwoCohomologyRingPUnitAlgEquiv u) with hc | hc <;> simp [hc]
      have h0 := congrArg (fun w : (TopCat.of PUnit.{1}).ModTwoCohomologyRing ↦ w 0) hu
      dsimp only [u] at h0
      rw [DirectSum.of_mul_of, DirectSum.of_eq_same, DirectSum.of_eq_same] at h0
      exact h0
    · have := TopCat.subsingleton_modTwoCohomology_punit_of_pos (by omega : 1 ≤ p + p)
      exact Subsingleton.elim _ _
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [Finset.range_one, Finset.sum_singleton,
        AlgebraicTopology.SteenrodSquares.cartanTerm_of_le _ _ _ _ _ _ le_rfl]
      rfl
    · have := TopCat.subsingleton_modTwoCohomology_punit_of_pos (by omega : 1 ≤ p + q + k)
      exact Subsingleton.elim _ _

/-- Base case (under standard Lean axioms): `(TopCat.of PUnit).modTwoGradedSqModule` under
  `punitModTwoSteenrodSquares`
satisfies `SatisfiesGradedAdem`. -/
theorem satisfiesGradedAdem_punitModTwoSteenrodSquares :
    (@modTwoGradedSqModule (TopCat.of PUnit.{1}) punitModTwoSteenrodSquares).SatisfiesGradedAdem :=
  by
  let _ := punitModTwoSteenrodSquares
  refine ⟨fun n ↦ LinearMap.ext fun a ↦ punitModTwoSteenrodSquares_zero n a, fun a b n ha _ ↦ ?_⟩
  have := TopCat.subsingleton_modTwoCohomology_punit_of_pos (by omega : 1 ≤ (n + b) + a)
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- Standard Lean axioms Kronecker-dual downward Steenrod operations on `(TopCat.of
  PUnit).ModTwoHomology`
($P_0 = \mathrm{id}$, $P_r = 0$ for $r \ge 1$). -/
@[instance_reducible] def punitModTwoDualSteenrodOps :
    AlgebraicTopology.DualSteenrodOps (ZMod 2) (TopCat.of PUnit.{1}).ModTwoHomology :=
  AlgebraicTopology.trivialDualSteenrodOps (ZMod 2) (TopCat.of PUnit.{1}).ModTwoHomology

/-- Base case (under standard Lean axioms): `punitModTwoDualSteenrodOps` is Kronecker-dual to
`punitModTwoSteenrodSquares` on `TopCat.of PUnit`. -/
theorem isKroneckerDualSteenrod_punit :
    @IsKroneckerDualSteenrod (TopCat.of PUnit.{1})
      punitModTwoSteenrodSquares punitModTwoDualSteenrodOps := by
  let _ := punitModTwoSteenrodSquares
  let _ := punitModTwoDualSteenrodOps
  have hP0 (w : (TopCat.of PUnit.{1}).ModTwoHomology) :
      AlgebraicTopology.steenrodP (R := ZMod 2) 0 w = w := rfl
  have hPpos {r : ℕ} (hr : r ≠ 0) (w : (TopCat.of PUnit.{1}).ModTwoHomology) :
      AlgebraicTopology.steenrodP (R := ZMod 2) r w = 0 := by
    change (if r = 0 then LinearMap.id else 0) w = 0
    simp [hr]
  refine ⟨fun {r n} h z ↦ hPpos (by omega) _, fun {r n} h z ↦ ?_, fun r m α z ↦ ?_⟩
  · rcases eq_or_ne r 0 with rfl | hr
    · rw [Nat.sub_zero, hP0]
      exact of_mem_modTwoHomologyPiece _ n z
    · rw [hPpos hr]
      exact Submodule.zero_mem _
  · rcases eq_or_ne r 0 with rfl | hr
    · change (TopCat.of PUnit.{1}).modTwoKronecker m
          (punitModTwoSteenrodSquares.sq 0 m α) z =
        (TopCat.of PUnit.{1}).modTwoKronecker m α
          (AlgebraicTopology.steenrodP (R := ZMod 2) 0 (DirectSum.of _ m z) m)
      rw [punitModTwoSteenrodSquares_zero, hP0, DirectSum.of_eq_same]
    · change (TopCat.of PUnit.{1}).modTwoKronecker (m + r)
          (punitModTwoSteenrodSquares.sq r m α) z =
        (TopCat.of PUnit.{1}).modTwoKronecker m α
          (AlgebraicTopology.steenrodP (R := ZMod 2) r (DirectSum.of _ (m + r) z) m)
      rw [punitModTwoSteenrodSquares_of_ne_zero hr, hPpos hr, DirectSum.zero_apply,
        map_zero, LinearMap.zero_apply, map_zero]

/-- Hypothesis-sharpness counterexample (under standard Lean axioms): setting $P_0 = 0$
(`AlgebraicTopology.zeroDualSteenrodOps`) violates `IsKroneckerDualSteenrod` on `TopCat.of PUnit`.
-/
theorem not_isKroneckerDualSteenrod_zeroDualSteenrodOps_punit :
    ¬ @IsKroneckerDualSteenrod (TopCat.of PUnit.{1}) punitModTwoSteenrodSquares
        (AlgebraicTopology.zeroDualSteenrodOps (ZMod 2) (TopCat.of PUnit.{1}).ModTwoHomology) := by
  let _ := punitModTwoSteenrodSquares
  let _ := AlgebraicTopology.zeroDualSteenrodOps (ZMod 2) (TopCat.of PUnit.{1}).ModTwoHomology
  intro hd
  have hk := hd.kronecker_sq 0 0 ((TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2))
    (modTwoPointClassZero (PUnit.unit : TopCat.of PUnit.{1}))
  change (TopCat.of PUnit.{1}).modTwoKronecker 0
      (punitModTwoSteenrodSquares.sq 0 0
        ((TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2)))
      (modTwoPointClassZero (PUnit.unit : TopCat.of PUnit.{1})) =
    (TopCat.of PUnit.{1}).modTwoKronecker 0
      ((TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2))
      ((AlgebraicTopology.steenrodP (R := ZMod 2) 0
        (modTwoPointClass (PUnit.unit : TopCat.of PUnit.{1}))) 0) at hk
  rw [punitModTwoSteenrodSquares_zero, modTwoKronecker_zero_one_pointClass,
    AlgebraicTopology.zeroDualSteenrodOps_steenrodP, LinearMap.zero_apply,
    DirectSum.zero_apply, map_zero] at hk
  exact one_ne_zero hk

end TopCat

namespace AlgebraicTopology

/-- Degree-$0$ homology class $[0] = [[0]_{\mathrm{pt}}] \in H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$. -/
def qsZeroClassZero : QSZero.ModTwoHomology :=
  TopCat.modTwoPointClass qsZeroPointZero

/-- Degree-$0$ homology class $[1] = [[1]_{\mathrm{pt}}] \in H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$. -/
def qsZeroClassOne : QSZero.ModTwoHomology :=
  TopCat.modTwoPointClass qsZeroPointOne

/-- `qsZeroClassZero` lies in `QSZero.modTwoHomologyPiece 0`. -/
theorem qsZeroClassZero_mem_piece_zero : qsZeroClassZero ∈ QSZero.modTwoHomologyPiece 0 :=
  TopCat.modTwoPointClass_mem_piece_zero qsZeroPointZero

/-- `qsZeroClassOne` lies in `QSZero.modTwoHomologyPiece 0`. -/
theorem qsZeroClassOne_mem_piece_zero : qsZeroClassOne ∈ QSZero.modTwoHomologyPiece 0 :=
  TopCat.modTwoPointClass_mem_piece_zero qsZeroPointOne

end AlgebraicTopology
