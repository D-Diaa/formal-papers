module

public import PaperLib.AlgebraicTopology.CharacteristicClass.DualStiefelWhitney
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Hyperoctahedral Actions on Stiefel Manifolds and Weight Representations

Equivariant topological infrastructure for the hyperoctahedral group
$\mathcal{B}_k = \mathfrak{S}_2 \wr \mathfrak{S}_k$ (`HyperoctGroup k`) acting freely by signed
permutations on the Stiefel manifold `TauCeti.stiefel E k` of orthonormal $k$-frames and linearly on
real signed-subset representations (`SignedSubsetRep`, `WalshRep`, `SubsetSignRep`), together with
the mod-2 symmetric Euler polynomial `hyperoctEulerPoly` and the canonical direct-sum and
block-splitting decompositions of `WalshRep m k n`, proved under standard Lean axioms. Here
`HyperoctGroup k` is a transparent `abbrev` for `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin k)`
(keeping Stiefel-manifold topology decoupled from symmetric-group representation imports).

## Main declarations

- `PaperLib.Topology.BorsukUlam.HyperoctGroup`, `PaperLib.Topology.BorsukUlam.coordSign`,
  `PaperLib.Topology.BorsukUlam.actFrame`, `PaperLib.Topology.BorsukUlam.actStiefel`,
  `PaperLib.Topology.BorsukUlam.isFree_actStiefel`: transparent wreath-product model of
  $\mathcal{B}_k$, coordinate sign cocycle, and continuous free left action on
  `TauCeti.stiefel E k`.
- `PaperLib.Topology.BorsukUlam.SignedSubsetIndex`,
  `PaperLib.Topology.BorsukUlam.SignedSubsetRep`,
  `PaperLib.Topology.BorsukUlam.SignedSubsetRep.continuous_iff`,
  `PaperLib.Topology.BorsukUlam.SignedSubsetRep.smul_val`: generic real signed-subset
  representation indexed by a `Equiv.Perm (Fin k)`-equivariant index type.
- `PaperLib.Topology.BorsukUlam.WalshIndex`, `PaperLib.Topology.BorsukUlam.WalshRep`,
  `PaperLib.Topology.BorsukUlam.SubsetSignRep`: $m$-fold real Walsh representations and canonical
  $j$-subset sign representations.
- `PaperLib.Topology.BorsukUlam.weightSubmodule`, `PaperLib.Topology.BorsukUlam.weightMult`,
  `PaperLib.Topology.BorsukUlam.hyperoctEulerPoly`,
  `PaperLib.Topology.BorsukUlam.isSymmetric_hyperoctEulerPoly`,
  `PaperLib.Topology.BorsukUlam.hyperoctEulerPoly_prod`,
  `PaperLib.Topology.BorsukUlam.hyperoctEulerPoly_pi`,
  `PaperLib.Topology.BorsukUlam.weightMult_signedSubsetRep`,
  `PaperLib.Topology.BorsukUlam.hyperoctEulerPoly_subsetSignRep`: base-subgroup weight Euler
  polynomials and multiplicativity across products and finite families.
- `PaperLib.Topology.BorsukUlam.WalshRep.equivDirectSum`,
  `PaperLib.Topology.BorsukUlam.WalshRep.linearEquivDirectSum`,
  `PaperLib.Topology.BorsukUlam.hyperoctEulerPoly_walshRep`,
  `PaperLib.Topology.BorsukUlam.WalshRep.equivSplitBlock`,
  `PaperLib.Topology.BorsukUlam.WalshRep.linearEquivSplitBlock`,
  `PaperLib.Topology.BorsukUlam.weightMult_splitBlockComplement`,
  `PaperLib.Topology.BorsukUlam.subsetSumFactor_mul_hyperoctEulerPoly_splitBlock`: canonical
  direct-sum decomposition of `WalshRep m k n` into
  `Fin m → ∀ j : Finset.Icc 1 n, SubsetSignRep k j.1` and general splitting of an arbitrary
  `(r₀, j₀)`-subset block.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.Topology.BorsukUlam

/-! ### 1. Coordinate sign cocycle and Stiefel manifold action -/

/-- The hyperoctahedral group $\mathcal{B}_k = \mathfrak{S}_2 \wr \mathfrak{S}_k$ acting on
$k$-frames via signed coordinate permutations. -/
abbrev HyperoctGroup (k : ℕ) : Type := TauCeti.WreathProduct (Equiv.Perm Bool) (Fin k)

private def stiefelSignFlip {k : ℕ} (i : Fin k) : HyperoctGroup k :=
  SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true))

private theorem stiefelSignFlip_def {k : ℕ} (i : Fin k) :
    stiefelSignFlip i =
      (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) : HyperoctGroup k) :=
  (rfl)

private theorem right_stiefelSignFlip {k : ℕ} (i : Fin k) : (stiefelSignFlip i).right = 1 := (rfl)

private theorem left_stiefelSignFlip {k : ℕ} (i : Fin k) :
    (stiefelSignFlip i).left = Pi.mulSingle i (Equiv.swap false true) := (rfl)

private theorem left_stiefelSignFlip_self {k : ℕ} (i : Fin k) :
    (stiefelSignFlip i).left i = Equiv.swap false true := by
  simp [left_stiefelSignFlip]

private theorem left_stiefelSignFlip_of_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) :
    (stiefelSignFlip i).left j = 1 := by
  simp [left_stiefelSignFlip, h]

private def stiefelInclPerm (k : ℕ) : Equiv.Perm (Fin k) →* HyperoctGroup k :=
  SemidirectProduct.inr

private theorem stiefelInclPerm_def (k : ℕ) :
    stiefelInclPerm k = (SemidirectProduct.inr : Equiv.Perm (Fin k) →* HyperoctGroup k) := (rfl)

private theorem left_stiefelInclPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (stiefelInclPerm k σ).left = 1 := (rfl)

private theorem right_stiefelInclPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (stiefelInclPerm k σ).right = σ := (rfl)

private theorem stiefelInclPerm_mul_stiefelSignFlip {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    stiefelInclPerm k σ * stiefelSignFlip i = stiefelSignFlip (σ i) * stiefelInclPerm k σ := by
  refine SemidirectProduct.ext (funext fun j ↦ ?_)
    (by simp [SemidirectProduct.mul_right, right_stiefelInclPerm, right_stiefelSignFlip])
  simp only [TauCeti.PermutationWreathProduct.mul_left, left_stiefelInclPerm,
    right_stiefelInclPerm, right_stiefelSignFlip, inv_one, one_smul, Pi.one_apply, one_mul,
    mul_one, left_stiefelSignFlip, Equiv.Perm.smul_def, Equiv.Perm.coe_inv]
  by_cases hj : j = σ i
  · subst hj; simp
  · rw [Pi.mulSingle_eq_of_ne (fun h ↦ hj (by simpa using congrArg σ h)), Pi.mulSingle_eq_of_ne hj]

private lemma perm_bool_eq_one_of_apply_false_eq_false {e : Equiv.Perm Bool}
    (h : e false = false) : e = 1 := by
  revert e h; decide

private lemma perm_bool_mul_apply_false (e₁ e₂ : Equiv.Perm Bool) :
    (e₁ * e₂) false = xor (e₁ false) (e₂ false) := by
  revert e₁ e₂; decide

private lemma sign_ite_xor (a b : Bool) :
    (if xor a b then (-1 : ℝ) else 1) = (if a then (-1 : ℝ) else 1) * (if b then -1 else 1) := by
  cases a <;> cases b <;> norm_num

/-- Real sign `±1` carried by the `i`-th base coordinate of `g : HyperoctGroup k`. -/
def coordSign {k : ℕ} (g : HyperoctGroup k) (i : Fin k) : ℝ :=
  if g.left i false then -1 else 1

/-- Definitional unfolding of `PaperLib.Topology.BorsukUlam.coordSign`. -/
theorem coordSign_def {k : ℕ} (g : HyperoctGroup k) (i : Fin k) :
    coordSign g i = if g.left i false then -1 else 1 := (rfl)

/-- The identity element of `HyperoctGroup k` has coordinate sign `1` everywhere. -/
@[simp, grind =]
theorem coordSign_one {k : ℕ} (i : Fin k) : coordSign (1 : HyperoctGroup k) i = 1 := by
  simp [coordSign_def]

/-- Cocycle multiplication identity for `PaperLib.Topology.BorsukUlam.coordSign`. -/
theorem coordSign_mul {k : ℕ} (g h : HyperoctGroup k) (i : Fin k) :
    coordSign (g * h) i = coordSign g i * coordSign h (g.right⁻¹ i) := by
  simp only [coordSign_def, TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def,
    perm_bool_mul_apply_false, sign_ite_xor]

/-- Every coordinate sign squares to `1`. -/
@[simp, grind =]
theorem coordSign_sq {k : ℕ} (g : HyperoctGroup k) (i : Fin k) : coordSign g i ^ 2 = 1 := by
  rw [coordSign_def]; split_ifs <;> norm_num

/-- Multiplying a coordinate sign by itself yields `1`. -/
theorem coordSign_mul_self {k : ℕ} (g : HyperoctGroup k) (i : Fin k) :
    coordSign g i * coordSign g i = 1 := by
  simpa only [sq] using coordSign_sq g i

/-- Every coordinate sign has absolute value `1`. -/
@[simp, grind =]
theorem abs_coordSign {k : ℕ} (g : HyperoctGroup k) (i : Fin k) : |coordSign g i| = 1 := by
  rw [coordSign_def]; split_ifs <;> norm_num

/-- Every coordinate sign takes values in `{1, -1}`. -/
theorem coordSign_eq_one_or_neg_one {k : ℕ} (g : HyperoctGroup k) (i : Fin k) :
    coordSign g i = 1 ∨ coordSign g i = -1 := by
  rw [coordSign_def]; split_ifs <;> simp

/-- Every coordinate sign is nonzero. -/
theorem coordSign_ne_zero {k : ℕ} (g : HyperoctGroup k) (i : Fin k) : coordSign g i ≠ 0 := by
  rw [coordSign_def]; split_ifs <;> norm_num

/-- Coordinate sign of `g⁻¹` at `i` equals the coordinate sign of `g` at `g.right i`. -/
@[simp, grind =]
theorem coordSign_inv {k : ℕ} (g : HyperoctGroup k) (i : Fin k) :
    coordSign g⁻¹ i = coordSign g (g.right i) := by
  have h1 := coordSign_mul g⁻¹ g i
  rw [inv_mul_cancel, coordSign_one, SemidirectProduct.inv_right, inv_inv] at h1
  have h2 := congrArg (· * coordSign g (g.right i)) h1.symm
  simpa only [mul_assoc, coordSign_mul_self, mul_one, one_mul] using h2

private theorem coordSign_stiefelSignFlip_self {k : ℕ} (i : Fin k) :
    coordSign (stiefelSignFlip i) i = -1 := by
  simp [coordSign_def, left_stiefelSignFlip_self]

private theorem coordSign_stiefelSignFlip_of_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) :
    coordSign (stiefelSignFlip i) j = 1 := by
  simp [coordSign_def, left_stiefelSignFlip_of_ne h]

private theorem coordSign_stiefelSignFlip {k : ℕ} (i j : Fin k) :
    coordSign (stiefelSignFlip i) j = if j = i then -1 else 1 := by
  by_cases h : j = i
  · subst h; simp [coordSign_stiefelSignFlip_self]
  · simp [h, coordSign_stiefelSignFlip_of_ne]

/-- `coordSign g i = 1` if and only if the `i`-th base permutation of `g` is `1`. -/
theorem coordSign_eq_one_iff {k : ℕ} (g : HyperoctGroup k) (i : Fin k) :
    coordSign g i = 1 ↔ g.left i = 1 := by
  rw [coordSign_def]
  constructor
  · intro h
    by_cases hf : g.left i false = true
    · simp [hf] at h; norm_num at h
    · exact perm_bool_eq_one_of_apply_false_eq_false (Bool.eq_false_iff.mpr hf)
  · intro h; simp [h]

/-- Left action of `HyperoctGroup k` on `k`-frames `Fin k → E` by coordinatewise sign flips
and index permutation `g.right⁻¹`. -/
def actFrame {E : Type*} [MulAction ℝ E] {k : ℕ} (g : HyperoctGroup k)
    (v : Fin k → E) : Fin k → E :=
  fun i ↦ coordSign g i • v (g.right⁻¹ i)

/-- Definitional unfolding of `PaperLib.Topology.BorsukUlam.actFrame`. -/
theorem actFrame_def {E : Type*} [MulAction ℝ E] {k : ℕ} (g : HyperoctGroup k)
    (v : Fin k → E) :
    actFrame g v = fun i ↦ coordSign g i • v (g.right⁻¹ i) := (rfl)

/-- Pointwise evaluation of `PaperLib.Topology.BorsukUlam.actFrame`. -/
@[simp, grind =]
theorem actFrame_apply {E : Type*} [MulAction ℝ E] {k : ℕ} (g : HyperoctGroup k)
    (v : Fin k → E) (i : Fin k) :
    actFrame g v i = coordSign g i • v (g.right⁻¹ i) := (rfl)

/-- The identity of `HyperoctGroup k` fixes every `k`-frame under `actFrame`. -/
@[simp, grind =]
theorem actFrame_one {E : Type*} [MulAction ℝ E] {k : ℕ} (v : Fin k → E) :
    actFrame (1 : HyperoctGroup k) v = v := by
  ext i
  simp [actFrame_apply]

/-- Associativity of the left `HyperoctGroup k`-action `actFrame`. -/
theorem actFrame_mul {E : Type*} [MulAction ℝ E] {k : ℕ} (g h : HyperoctGroup k)
    (v : Fin k → E) :
    actFrame (g * h) v = actFrame g (actFrame h v) := by
  ext i
  simp only [actFrame_apply, coordSign_mul, SemidirectProduct.mul_right, mul_inv_rev,
    Equiv.Perm.coe_mul, Function.comp_apply, smul_smul]

/-- The action `actFrame g` preserves `Orthonormal ℝ`. -/
theorem orthonormal_actFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (g : HyperoctGroup k) {v : Fin k → E} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (actFrame g v) := by
  refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · rw [actFrame_apply, norm_smul, Real.norm_eq_abs, abs_coordSign, one_mul, hv.1]
  · dsimp only
    rw [actFrame_apply, actFrame_apply, real_inner_smul_left, inner_smul_right]
    have hne : g.right⁻¹ i ≠ g.right⁻¹ j := g.right⁻¹.injective.ne hij
    rw [hv.2 hne, mul_zero, mul_zero]

/-- The action `actFrame g` maps `TauCeti.stiefel E k` into itself. -/
theorem mem_stiefel_actFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (g : HyperoctGroup k) {v : Fin k → E} (hv : v ∈ TauCeti.stiefel E k) :
    actFrame g v ∈ TauCeti.stiefel E k :=
  TauCeti.mem_stiefel_iff.mpr (orthonormal_actFrame g (TauCeti.mem_stiefel_iff.mp hv))

/-- For each `g : HyperoctGroup k`, `actFrame g` is continuous on `Fin k → E`. -/
@[fun_prop]
theorem continuous_actFrame {E : Type*} [TopologicalSpace E] [MulAction ℝ E]
    [ContinuousConstSMul ℝ E] {k : ℕ} (g : HyperoctGroup k) :
    Continuous (actFrame g : (Fin k → E) → (Fin k → E)) :=
  continuous_pi fun i ↦ (continuous_apply (g.right⁻¹ i)).const_smul (coordSign g i)

/-- Left action of `HyperoctGroup k` on the Stiefel manifold `TauCeti.stiefel E k`. -/
def actStiefel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (g : HyperoctGroup k) (v : TauCeti.stiefel E k) : TauCeti.stiefel E k :=
  ⟨actFrame g v.1, mem_stiefel_actFrame g v.2⟩

/-- Definitional unfolding of `PaperLib.Topology.BorsukUlam.actStiefel`. -/
theorem actStiefel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (g : HyperoctGroup k) (v : TauCeti.stiefel E k) :
    actStiefel g v = ⟨actFrame g v.1, mem_stiefel_actFrame g v.2⟩ := (rfl)

/-- Underlying `k`-frame coercion of `actStiefel g v`. -/
@[simp, grind =]
theorem coe_actStiefel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (g : HyperoctGroup k) (v : TauCeti.stiefel E k) :
    (actStiefel g v : Fin k → E) = actFrame g v.1 := (rfl)

/-- Coordinatewise evaluation of `actStiefel g v`. -/
@[simp, grind =]
theorem actStiefel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (g : HyperoctGroup k) (v : TauCeti.stiefel E k) (i : Fin k) :
    (actStiefel g v).1 i = coordSign g i • v.1 (g.right⁻¹ i) := (rfl)

/-- The identity of `HyperoctGroup k` acts trivially on `TauCeti.stiefel E k`. -/
@[simp, grind =]
theorem actStiefel_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (v : TauCeti.stiefel E k) :
    actStiefel (1 : HyperoctGroup k) v = v :=
  Subtype.ext (actFrame_one v.1)

/-- Left-action associativity for `PaperLib.Topology.BorsukUlam.actStiefel`. -/
theorem actStiefel_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (g h : HyperoctGroup k) (v : TauCeti.stiefel E k) :
    actStiefel (g * h) v = actStiefel g (actStiefel h v) :=
  Subtype.ext (actFrame_mul g h v.1)

/-- For each `g : HyperoctGroup k`, `actStiefel g` is a continuous self-map of
`TauCeti.stiefel E k`. -/
@[fun_prop]
theorem continuous_actStiefel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (g : HyperoctGroup k) :
    Continuous (actStiefel g : TauCeti.stiefel E k → TauCeti.stiefel E k) :=
  Continuous.subtype_mk ((continuous_actFrame g).comp continuous_subtype_val) _

/-- The `HyperoctGroup k`-action `actStiefel` on `TauCeti.stiefel E k` is free. -/
theorem isFree_actStiefel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {g : HyperoctGroup k} {v : TauCeti.stiefel E k} (h : actStiefel g v = v) :
    g = 1 := by
  have hv : Orthonormal ℝ v.1 := TauCeti.mem_stiefel_iff.mp v.2
  have hcoord : ∀ i : Fin k, coordSign g i • v.1 (g.right⁻¹ i) = v.1 i := fun i ↦ by
    simpa only [actStiefel_apply] using congrArg (fun w : TauCeti.stiefel E k ↦ w.1 i) h
  have hright_inv : ∀ i : Fin k, g.right⁻¹ i = i := fun i ↦ by
    by_contra hne
    have hinner := congrArg (inner ℝ (v.1 i)) (hcoord i)
    rw [inner_smul_right, hv.2 (Ne.symm hne), mul_zero, real_inner_self_eq_norm_sq,
      hv.1 i, one_pow] at hinner
    exact zero_ne_one hinner
  have hright_eq : g.right = 1 := by
    have hinv : g.right⁻¹ = 1 := Equiv.Perm.ext hright_inv
    simpa only [inv_inv, inv_one] using congrArg Inv.inv hinv
  have hleft_eq : g.left = 1 := by
    funext i
    have hi := congrArg (inner ℝ (v.1 i)) (hcoord i)
    rw [hright_inv i, inner_smul_right, real_inner_self_eq_norm_sq, hv.1 i, one_pow, mul_one] at hi
    exact (coordSign_eq_one_iff g i).mp hi
  exact SemidirectProduct.ext hleft_eq hright_eq

/-! ### 2. Generic signed-subset representations -/

universe u v

/-- Typeclass equipping an index type `ι` with a `Finset (Fin k)`-valued subset map `subset`
and an equivariant left `Equiv.Perm (Fin k)`-action `permAct`. -/
class SignedSubsetIndex (k : ℕ) (ι : Type u) where
  /-- Coordinate subset of `Fin k` associated to an index `x : ι`. -/
  subset : ι → Finset (Fin k)
  /-- Left action of `Equiv.Perm (Fin k)` on `ι`. -/
  permAct : Equiv.Perm (Fin k) → ι → ι
  /-- Identity permutation fixes every index. -/
  permAct_one : ∀ x : ι, permAct 1 x = x
  /-- Left-action associativity for `permAct`. -/
  permAct_mul : ∀ (σ τ : Equiv.Perm (Fin k)) (x : ι), permAct (σ * τ) x = permAct σ (permAct τ x)
  /-- Equivariance of `subset` under `permAct`. -/
  subset_permAct : ∀ (σ : Equiv.Perm (Fin k)) (x : ι),
    subset (permAct σ x) = (subset x).map σ.toEmbedding

/-- Generic real `HyperoctGroup k`-representation indexed by `ι`, carrying the Euclidean product
topology and (when `[SignedSubsetIndex k ι]`) the linear action
`(g • a).val x = (∏ i ∈ SignedSubsetIndex.subset k x, coordSign g i) *`
`a.val (SignedSubsetIndex.permAct g.right⁻¹ x)`. -/
@[ext]
structure SignedSubsetRep (k : ℕ) (ι : Type u) where
  /-- Coordinate evaluation map `x ↦ a_x ∈ ℝ`. -/
  val : ι → ℝ

namespace SignedSubsetRep

/-- Injectivity of `SignedSubsetRep.val`. -/
theorem val_injective {k : ℕ} {ι : Type u} :
    Function.Injective (SignedSubsetRep.val : SignedSubsetRep k ι → ι → ℝ) :=
  fun _ _ h ↦ SignedSubsetRep.ext h

/-- Zero element on `SignedSubsetRep k ι`. -/
instance instZero (k : ℕ) (ι : Type u) : Zero (SignedSubsetRep k ι) := ⟨⟨0⟩⟩

/-- Addition on `SignedSubsetRep k ι`. -/
instance instAdd (k : ℕ) (ι : Type u) : Add (SignedSubsetRep k ι) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Negation on `SignedSubsetRep k ι`. -/
instance instNeg (k : ℕ) (ι : Type u) : Neg (SignedSubsetRep k ι) := ⟨fun a ↦ ⟨-a.val⟩⟩

/-- Subtraction on `SignedSubsetRep k ι`. -/
instance instSub (k : ℕ) (ι : Type u) : Sub (SignedSubsetRep k ι) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

/-- Natural-number scalar multiplication on `SignedSubsetRep k ι`. -/
instance instSMulNat (k : ℕ) (ι : Type u) : SMul ℕ (SignedSubsetRep k ι) :=
  ⟨fun c a ↦ ⟨c • a.val⟩⟩

/-- Integer scalar multiplication on `SignedSubsetRep k ι`. -/
instance instSMulInt (k : ℕ) (ι : Type u) : SMul ℤ (SignedSubsetRep k ι) :=
  ⟨fun c a ↦ ⟨c • a.val⟩⟩

/-- Real scalar multiplication on `SignedSubsetRep k ι`. -/
instance instSMulReal (k : ℕ) (ι : Type u) : SMul ℝ (SignedSubsetRep k ι) :=
  ⟨fun c a ↦ ⟨c • a.val⟩⟩

/-- Coordinate evaluation of `0 : SignedSubsetRep k ι`. -/
@[simp, grind =]
theorem zero_val {k : ℕ} {ι : Type u} (x : ι) : (0 : SignedSubsetRep k ι).val x = 0 := (rfl)

/-- Coordinate evaluation of `a + b` in `SignedSubsetRep k ι`. -/
@[simp, grind =]
theorem add_val {k : ℕ} {ι : Type u} (a b : SignedSubsetRep k ι) (x : ι) :
    (a + b).val x = a.val x + b.val x := (rfl)

/-- Coordinate evaluation of `-a` in `SignedSubsetRep k ι`. -/
@[simp, grind =]
theorem neg_val {k : ℕ} {ι : Type u} (a : SignedSubsetRep k ι) (x : ι) :
    (-a).val x = -a.val x := (rfl)

/-- Coordinate evaluation of `a - b` in `SignedSubsetRep k ι`. -/
@[simp, grind =]
theorem sub_val {k : ℕ} {ι : Type u} (a b : SignedSubsetRep k ι) (x : ι) :
    (a - b).val x = a.val x - b.val x := (rfl)

/-- Coordinate evaluation of natural-number scalar multiplication on `SignedSubsetRep k ι`. -/
theorem nsmul_val {k : ℕ} {ι : Type u} (c : ℕ) (a : SignedSubsetRep k ι) (x : ι) :
    (c • a).val x = c • a.val x := (rfl)

/-- Coordinate evaluation of integer scalar multiplication on `SignedSubsetRep k ι`. -/
theorem zsmul_val {k : ℕ} {ι : Type u} (c : ℤ) (a : SignedSubsetRep k ι) (x : ι) :
    (c • a).val x = c • a.val x := (rfl)

/-- Coordinate evaluation of scalar multiplication by `c : ℝ` on `SignedSubsetRep k ι`. -/
@[simp, grind =]
theorem real_smul_val {k : ℕ} {ι : Type u} (c : ℝ) (a : SignedSubsetRep k ι) (x : ι) :
    (c • a).val x = c * a.val x := (rfl)

/-- Additive commutative group structure on `SignedSubsetRep k ι`. -/
instance instAddCommGroup (k : ℕ) (ι : Type u) : AddCommGroup (SignedSubsetRep k ι) :=
  val_injective.addCommGroup SignedSubsetRep.val
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `SignedSubsetRep k ι`. -/
instance instModuleReal (k : ℕ) (ι : Type u) : Module ℝ (SignedSubsetRep k ι) :=
  val_injective.module ℝ
    { toFun := SignedSubsetRep.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Explicit linear equivalence identifying `SignedSubsetRep k ι` with `ι → ℝ`. -/
def linearEquivFun (k : ℕ) (ι : Type u) : SignedSubsetRep k ι ≃ₗ[ℝ] (ι → ℝ) where
  toFun := SignedSubsetRep.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `SignedSubsetRep k ι` is finite-dimensional over `ℝ` whenever `ι` is finite. -/
instance instFiniteDimensional (k : ℕ) (ι : Type u) [Finite ι] :
    FiniteDimensional ℝ (SignedSubsetRep k ι) :=
  (linearEquivFun k ι).symm.finiteDimensional

/-- Product-induced Euclidean topology on `SignedSubsetRep k ι`. -/
instance instTopologicalSpace (k : ℕ) (ι : Type u) : TopologicalSpace (SignedSubsetRep k ι) :=
  TopologicalSpace.induced SignedSubsetRep.val inferInstance

/-- `SignedSubsetRep.val` is a topological inducing map onto `ι → ℝ`. -/
theorem isInducing_val (k : ℕ) (ι : Type u) :
    Topology.IsInducing (SignedSubsetRep.val : SignedSubsetRep k ι → ι → ℝ) :=
  ⟨rfl⟩

/-- `SignedSubsetRep.val` is continuous. -/
@[fun_prop]
theorem continuous_val (k : ℕ) (ι : Type u) :
    Continuous (SignedSubsetRep.val : SignedSubsetRep k ι → ι → ℝ) :=
  (isInducing_val k ι).continuous

/-- Each coordinate evaluation `a ↦ a.val x` on `SignedSubsetRep k ι` is continuous. -/
@[fun_prop]
theorem continuous_apply {k : ℕ} {ι : Type u} (x : ι) :
    Continuous (fun a : SignedSubsetRep k ι ↦ a.val x) :=
  (_root_.continuous_apply x).comp (continuous_val k ι)

/-- A map into `SignedSubsetRep k ι` is continuous iff every coordinate is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {k : ℕ} {ι : Type u}
    {f : X → SignedSubsetRep k ι} :
    Continuous f ↔ ∀ x : ι, Continuous fun t ↦ (f t).val x := by
  rw [(isInducing_val k ι).continuous_iff, continuous_pi_iff]
  rfl

/-- Constructor form of `SignedSubsetRep.continuous_iff`. -/
theorem continuous_mk_iff {X : Type*} [TopologicalSpace X] {k : ℕ} {ι : Type u}
    {f : X → ι → ℝ} :
    Continuous (fun t ↦ (⟨f t⟩ : SignedSubsetRep k ι)) ↔
      ∀ x : ι, Continuous fun t ↦ f t x :=
  continuous_iff

/-- `SignedSubsetRep k ι` is Hausdorff (`T2Space`). -/
instance instT2Space (k : ℕ) (ι : Type u) : T2Space (SignedSubsetRep k ι) :=
  T2Space.of_injective_continuous val_injective (continuous_val k ι)

/-- `SignedSubsetRep k ι` is a topological additive group. -/
instance instIsTopologicalAddGroup (k : ℕ) (ι : Type u) :
    IsTopologicalAddGroup (SignedSubsetRep k ι) where
  continuous_add := continuous_iff.mpr fun x ↦
    ((continuous_apply x).fst'.add (continuous_apply x).snd').congr fun _ ↦ rfl
  continuous_neg := continuous_iff.mpr fun x ↦ (continuous_apply x).neg.congr fun _ ↦ rfl

/-- Real scalar multiplication on `SignedSubsetRep k ι` is jointly continuous. -/
instance instContinuousSMulReal (k : ℕ) (ι : Type u) :
    ContinuousSMul ℝ (SignedSubsetRep k ι) where
  continuous_smul := continuous_iff.mpr fun x ↦
    (continuous_fst.mul ((continuous_apply x).comp continuous_snd)).congr fun _ ↦ rfl

section HyperoctAction

variable {k : ℕ} {ι : Type u} [SignedSubsetIndex k ι]

/-- Scalar action of `HyperoctGroup k` on `SignedSubsetRep k ι`. -/
instance instSMulHyperoctGroup : SMul (HyperoctGroup k) (SignedSubsetRep k ι) where
  smul g a := ⟨fun x ↦
    (∏ i ∈ SignedSubsetIndex.subset (k := k) x, coordSign g i) *
      a.val (SignedSubsetIndex.permAct (k := k) g.right⁻¹ x)⟩

/-- Coordinate evaluation of the `HyperoctGroup k`-action on `SignedSubsetRep k ι`. -/
@[simp, grind =]
theorem smul_val (g : HyperoctGroup k) (a : SignedSubsetRep k ι) (x : ι) :
    (g • a).val x =
      (∏ i ∈ SignedSubsetIndex.subset (k := k) x, coordSign g i) *
        a.val (SignedSubsetIndex.permAct (k := k) g.right⁻¹ x) :=
  (rfl)

/-- Distributive left `HyperoctGroup k`-action on `SignedSubsetRep k ι`. -/
instance instDistribMulActionHyperoctGroup :
    DistribMulAction (HyperoctGroup k) (SignedSubsetRep k ι) where
  one_smul a := by
    ext x
    simp [smul_val, SignedSubsetIndex.permAct_one]
  mul_smul g h a := by
    ext x
    simp only [smul_val, SemidirectProduct.mul_right, mul_inv_rev,
      SignedSubsetIndex.permAct_mul]
    rw [Finset.prod_congr rfl fun i _ ↦ coordSign_mul g h i, Finset.prod_mul_distrib]
    have hprod :
        (∏ i ∈ SignedSubsetIndex.subset (k := k) x, coordSign h (g.right⁻¹ i)) =
          ∏ j ∈ SignedSubsetIndex.subset (k := k)
            (SignedSubsetIndex.permAct (k := k) g.right⁻¹ x), coordSign h j := by
      rw [SignedSubsetIndex.subset_permAct, Finset.prod_map]
      rfl
    rw [hprod]
    ring
  smul_zero g := by ext x; simp [smul_val]
  smul_add g a b := by ext x; simp [smul_val, mul_add]

/-- Each group element `g : HyperoctGroup k` acts continuously on `SignedSubsetRep k ι`. -/
@[fun_prop]
theorem continuous_const_smul (g : HyperoctGroup k) :
    Continuous (fun a : SignedSubsetRep k ι ↦ g • a) :=
  continuous_iff.mpr fun x ↦
    ((continuous_const (y := ∏ i ∈ SignedSubsetIndex.subset (k := k) x, coordSign g i)).mul
      (continuous_apply (SignedSubsetIndex.permAct (k := k) g.right⁻¹ x))).congr
      fun _ ↦ rfl

/-- `ContinuousConstSMul` instance for `HyperoctGroup k` acting on `SignedSubsetRep k ι`. -/
instance instContinuousConstSMulHyperoctGroup :
    ContinuousConstSMul (HyperoctGroup k) (SignedSubsetRep k ι) where
  continuous_const_smul := continuous_const_smul

/-- Scalar multiplication by `ℝ` commutes with the `HyperoctGroup k`-action on
`SignedSubsetRep k ι`. -/
instance instSMulCommClassRealHyperoctGroup :
    SMulCommClass ℝ (HyperoctGroup k) (SignedSubsetRep k ι) where
  smul_comm c g a := by ext x; simp only [real_smul_val, smul_val]; ring

end HyperoctAction

end SignedSubsetRep

/-! ### 3. Walsh index sets, Walsh representations, and subset-sign representations -/

/-- Index set of nonempty subsets of `Fin k` of cardinality at most `n`, indexing the
coordinates of the Walsh representation `PaperLib.Topology.BorsukUlam.WalshRep m k n`. -/
@[ext]
structure WalshIndex (k n : ℕ) where
  /-- Underlying subset of `Fin k`. -/
  val : Finset (Fin k)
  /-- Nonemptiness bound `1 ≤ val.card`. -/
  one_le_card : 1 ≤ val.card
  /-- Upper cardinality bound `val.card ≤ n`. -/
  card_le : val.card ≤ n

namespace WalshIndex

/-- Equivalence between `WalshIndex k n` and the subtype
`{I : Finset (Fin k) // 1 ≤ I.card ∧ I.card ≤ n}`. -/
def equivSubtype (k n : ℕ) :
    WalshIndex k n ≃ {I : Finset (Fin k) // 1 ≤ I.card ∧ I.card ≤ n} where
  toFun I := ⟨I.val, I.one_le_card, I.card_le⟩
  invFun I := ⟨I.1, I.2.1, I.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `WalshIndex k n`. -/
instance instDecidableEq (k n : ℕ) : DecidableEq (WalshIndex k n) :=
  (equivSubtype k n).decidableEq

/-- Finite type instance on `WalshIndex k n`. -/
instance instFintype (k n : ℕ) : Fintype (WalshIndex k n) :=
  Fintype.ofEquiv _ (equivSubtype k n).symm

/-- `WalshIndex k n` is nonempty whenever `1 ≤ n` and `1 ≤ k`. -/
theorem nonempty_of_one_le {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nonempty (WalshIndex k n) :=
  ⟨⟨{⟨0, hk⟩}, by simp, by simpa using hn⟩⟩

/-- `WalshIndex k n` is nonempty whenever `1 ≤ n` and `n ≤ k`. -/
theorem nonempty {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) : Nonempty (WalshIndex k n) :=
  nonempty_of_one_le hn (hn.trans hnk)

/-- Image of a `WalshIndex k n` under a coordinate permutation `σ : Equiv.Perm (Fin k)`. -/
def mapPerm {k n : ℕ} (σ : Equiv.Perm (Fin k)) (I : WalshIndex k n) : WalshIndex k n where
  val := I.val.map σ.toEmbedding
  one_le_card := by simpa only [Finset.card_map] using I.one_le_card
  card_le := by simpa only [Finset.card_map] using I.card_le

/-- Definitional evaluation of `(I.mapPerm σ).val`. -/
@[simp, grind =]
theorem mapPerm_val {k n : ℕ} (σ : Equiv.Perm (Fin k)) (I : WalshIndex k n) :
    (I.mapPerm σ).val = I.val.map σ.toEmbedding := (rfl)

/-- Mapping by the identity permutation fixes every `WalshIndex`. -/
@[simp, grind =]
theorem mapPerm_one {k n : ℕ} (I : WalshIndex k n) :
    I.mapPerm (1 : Equiv.Perm (Fin k)) = I := by
  ext x
  simp only [mapPerm_val, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq,
    exists_eq_right]

/-- Mapping by a product `σ * τ` composes `mapPerm τ` followed by `mapPerm σ` (left action). -/
theorem mapPerm_mul {k n : ℕ} (σ τ : Equiv.Perm (Fin k)) (I : WalshIndex k n) :
    I.mapPerm (σ * τ) = (I.mapPerm τ).mapPerm σ := by
  ext x
  simp only [mapPerm_val, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨τ a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- Every `I : WalshIndex 1 1` has underlying set `Finset.univ`. -/
@[simp, grind =]
theorem val_eq_univ_one_one (I : WalshIndex 1 1) : I.val = Finset.univ := by
  have hsub : I.val ⊆ (Finset.univ : Finset (Fin 1)) := Finset.subset_univ _
  have hcard : I.val.card = (Finset.univ : Finset (Fin 1)).card := by
    have h1 := I.one_le_card
    have h2 := I.card_le
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

/-- `WalshIndex 1 1` is a `Unique` singleton type. -/
instance instUniqueOneOne : Unique (WalshIndex 1 1) where
  default := ⟨Finset.univ, by simp, by simp⟩
  uniq I := by ext x; simp

/-- `SignedSubsetIndex` structure on `WalshIndex k n`. -/
instance instSignedSubsetIndex (k n : ℕ) : SignedSubsetIndex k (WalshIndex k n) where
  subset I := I.val
  permAct σ I := I.mapPerm σ
  permAct_one := mapPerm_one
  permAct_mul := mapPerm_mul
  subset_permAct := mapPerm_val

end WalshIndex

/-- `SignedSubsetIndex` structure on `Fin m × WalshIndex k n` via the second coordinate. -/
instance instSignedSubsetIndexProdWalsh (m k n : ℕ) :
    SignedSubsetIndex k (Fin m × WalshIndex k n) where
  subset p := p.2.val
  permAct σ p := (p.1, p.2.mapPerm σ)
  permAct_one p := Prod.ext rfl (WalshIndex.mapPerm_one p.2)
  permAct_mul σ τ p := Prod.ext rfl (WalshIndex.mapPerm_mul σ τ p.2)
  subset_permAct σ p := WalshIndex.mapPerm_val σ p.2

/-- The $m$-fold real Walsh representation space of `HyperoctGroup k` indexed by
`Fin m × WalshIndex k n`, of dimension $m \sum_{j=1}^n \binom{k}{j}$. -/
abbrev WalshRep (m k n : ℕ) : Type := SignedSubsetRep k (Fin m × WalshIndex k n)

namespace WalshRep

/-- Explicit curried linear equivalence identifying `WalshRep m k n` with
`Fin m → WalshIndex k n → ℝ`. -/
def linearEquivFun (m k n : ℕ) : WalshRep m k n ≃ₗ[ℝ] (Fin m → WalshIndex k n → ℝ) where
  toFun a r I := a.val (r, I)
  invFun f := ⟨Function.uncurry f⟩
  left_inv _ := SignedSubsetRep.ext (funext fun ⟨_, _⟩ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end WalshRep

/-- `SignedSubsetIndex` structure on `j`-element subsets `{I : Finset (Fin k) // I.card = j}`. -/
instance instSignedSubsetIndexSubsetCard (k j : ℕ) :
    SignedSubsetIndex k {I : Finset (Fin k) // I.card = j} where
  subset I := I.1
  permAct σ I := ⟨I.1.map σ.toEmbedding, (Finset.card_map _).trans I.2⟩
  permAct_one I := Subtype.ext (Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right])
  permAct_mul σ τ I := Subtype.ext (Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨τ a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩)
  subset_permAct _ _ := rfl

/-- Canonical real `HyperoctGroup k`-representation on `j`-element subsets
`{I : Finset (Fin k) // I.card = j}`, where `g` permutes `I ↦ I.map g.right⁻¹` and scales by
`∏ i ∈ I, coordSign g i`. -/
abbrev SubsetSignRep (k j : ℕ) : Type :=
  SignedSubsetRep k {I : Finset (Fin k) // I.card = j}

/-! ### 4. Weight spaces and hyperoctahedral Euler polynomials -/

/-- Weight eigenspace submodule of `U` associated to `I : Finset (Fin k)`, consisting of vectors
on which each coordinate sign flip
`(SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) : HyperoctGroup k)` acts by `-1`
for `i ∈ I` and by `+1` for `i ∉ I`. -/
def weightSubmodule (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    (I : Finset (Fin k)) : Submodule ℝ U where
  carrier :=
    { u : U | ∀ i : Fin k,
      (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) : HyperoctGroup k) • u =
        (if i ∈ I then (-1 : ℝ) else 1) • u }
  zero_mem' i := by simp
  add_mem' ha hb i := by simp only [smul_add, ha i, hb i]
  smul_mem' c {_} hx i := by
    rw [← smul_comm c
      (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) : HyperoctGroup k),
      hx i, smul_comm c]

/-- Definitional unfolding of `PaperLib.Topology.BorsukUlam.weightSubmodule`. -/
theorem weightSubmodule_def (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    (I : Finset (Fin k)) :
    (weightSubmodule k U I : Set U) =
      { u : U | ∀ i : Fin k,
        (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) : HyperoctGroup k) • u =
          (if i ∈ I then (-1 : ℝ) else 1) • u } :=
  (rfl)

/-- Membership criterion for `PaperLib.Topology.BorsukUlam.weightSubmodule`. -/
@[grind =]
theorem mem_weightSubmodule_iff {k : ℕ} {U : Type v} [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    {I : Finset (Fin k)} {u : U} :
    u ∈ weightSubmodule k U I ↔
      ∀ i : Fin k,
        (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) : HyperoctGroup k) • u =
          (if i ∈ I then (-1 : ℝ) else 1) • u :=
  Iff.rfl

/-- Multiplicity `Module.finrank ℝ (weightSubmodule k U I)` of the weight `I` in `U`. -/
noncomputable def weightMult (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    (I : Finset (Fin k)) : ℕ :=
  Module.finrank ℝ (weightSubmodule k U I)

/-- Definitional unfolding of `PaperLib.Topology.BorsukUlam.weightMult`. -/
theorem weightMult_def (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    (I : Finset (Fin k)) :
    weightMult k U I = Module.finrank ℝ (weightSubmodule k U I) := (rfl)

/-- Mod-2 Euler polynomial of a `HyperoctGroup k`-representation `U` in
`(ZMod 2)[X₀, …, X_{k-1}]`, defined as `∏ I : Finset (Fin k), (∑ i ∈ I, X i) ^ weightMult k U I`.
-/
noncomputable def hyperoctEulerPoly (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U] :
    MvPolynomial (Fin k) (ZMod 2) :=
  ∏ I : Finset (Fin k), (∑ i ∈ I, MvPolynomial.X i) ^ weightMult k U I

/-- Definitional unfolding of `PaperLib.Topology.BorsukUlam.hyperoctEulerPoly`. -/
theorem hyperoctEulerPoly_def (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U] :
    hyperoctEulerPoly k U =
      ∏ I : Finset (Fin k), (∑ i ∈ I, MvPolynomial.X i) ^ weightMult k U I := (rfl)

private def weightSubmodulePermEquiv (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    (σ : Equiv.Perm (Fin k)) (I : Finset (Fin k)) :
    weightSubmodule k U I ≃ₗ[ℝ] weightSubmodule k U (I.map σ.toEmbedding) where
  toFun u := ⟨stiefelInclPerm k σ • u.1, mem_weightSubmodule_iff.mpr fun j ↦ by
    change stiefelSignFlip j • (stiefelInclPerm k σ • u.1) = _
    have hconj :
        stiefelSignFlip j * stiefelInclPerm k σ =
          stiefelInclPerm k σ * stiefelSignFlip (σ⁻¹ j) := by
      rw [stiefelInclPerm_mul_stiefelSignFlip]; simp
    have hu := mem_weightSubmodule_iff.mp u.2 (σ⁻¹ j)
    rw [← stiefelSignFlip_def] at hu
    rw [← mul_smul, hconj, mul_smul, hu, smul_comm _ (stiefelInclPerm k σ)]
    congr 2; simp [Finset.mem_map_equiv]⟩
  invFun v := ⟨stiefelInclPerm k σ⁻¹ • v.1, mem_weightSubmodule_iff.mpr fun j ↦ by
    change stiefelSignFlip j • (stiefelInclPerm k σ⁻¹ • v.1) = _
    have hconj :
        stiefelSignFlip j * stiefelInclPerm k σ⁻¹ =
          stiefelInclPerm k σ⁻¹ * stiefelSignFlip (σ j) := by
      rw [stiefelInclPerm_mul_stiefelSignFlip]; simp
    have hv := mem_weightSubmodule_iff.mp v.2 (σ j)
    rw [← stiefelSignFlip_def] at hv
    rw [← mul_smul, hconj, mul_smul, hv, smul_comm _ (stiefelInclPerm k σ⁻¹)]
    congr 2; simp⟩
  left_inv u := Subtype.ext (by
    dsimp only; rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul])
  right_inv v := Subtype.ext (by
    dsimp only; rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul])
  map_add' u₁ u₂ := Subtype.ext (smul_add (stiefelInclPerm k σ) u₁.1 u₂.1)
  map_smul' c u := Subtype.ext (smul_comm c (stiefelInclPerm k σ) u.1).symm

/-- Weight multiplicities of a `HyperoctGroup k`-representation are invariant under coordinate
permutations. -/
theorem weightMult_mapPerm (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    (σ : Equiv.Perm (Fin k)) (I : Finset (Fin k)) :
    weightMult k U (I.map σ.toEmbedding) = weightMult k U I := by
  simpa only [weightMult_def] using (weightSubmodulePermEquiv k U σ I).finrank_eq.symm

/-- `hyperoctEulerPoly k U` is a symmetric polynomial in `(ZMod 2)[X₀, …, X_{k-1}]`. -/
theorem isSymmetric_hyperoctEulerPoly (k : ℕ) (U : Type v) [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U] :
    (hyperoctEulerPoly k U).IsSymmetric := by
  intro σ
  rw [hyperoctEulerPoly_def, map_prod]
  refine Finset.prod_nbij' (fun I ↦ I.map σ.toEmbedding) (fun I ↦ I.map σ.symm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun I _ ↦ by ext x; simp [Finset.mem_map_equiv])
    (fun I _ ↦ by ext x; simp [Finset.mem_map_equiv]) (fun I _ ↦ ?_)
  rw [map_pow, map_sum, Finset.sum_map, weightMult_mapPerm]
  exact congrArg (· ^ weightMult k U I)
    (Finset.sum_congr rfl fun i _ ↦ MvPolynomial.rename_X σ i)

/-- Weight multiplicities are preserved by `HyperoctGroup k`-equivariant linear equivalences. -/
theorem weightMult_of_linearEquiv (k : ℕ) {U : Type u} {V : Type v}
    [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    [AddCommGroup V] [Module ℝ V]
    [DistribMulAction (HyperoctGroup k) V] [SMulCommClass ℝ (HyperoctGroup k) V]
    (e : U ≃ₗ[ℝ] V) (he : ∀ (g : HyperoctGroup k) (x : U), e (g • x) = g • e x)
    (I : Finset (Fin k)) :
    weightMult k U I = weightMult k V I := by
  let subEq : weightSubmodule k U I ≃ₗ[ℝ] weightSubmodule k V I :=
    { toFun := fun x ↦ ⟨e x.1, mem_weightSubmodule_iff.mpr fun i ↦ by
        rw [← he, mem_weightSubmodule_iff.mp x.2 i, map_smul]⟩
      invFun := fun y ↦ ⟨e.symm y.1, mem_weightSubmodule_iff.mpr fun i ↦ e.injective (by
        rw [he, e.apply_symm_apply, mem_weightSubmodule_iff.mp y.2 i, map_smul,
          e.apply_symm_apply])⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (e.map_add x₁.1 x₂.1)
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1) }
  rw [weightMult_def, weightMult_def, subEq.finrank_eq]

/-- `hyperoctEulerPoly` is invariant under `HyperoctGroup k`-equivariant linear equivalences. -/
theorem hyperoctEulerPoly_of_linearEquiv (k : ℕ) {U : Type u} {V : Type v}
    [AddCommGroup U] [Module ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    [AddCommGroup V] [Module ℝ V]
    [DistribMulAction (HyperoctGroup k) V] [SMulCommClass ℝ (HyperoctGroup k) V]
    (e : U ≃ₗ[ℝ] V) (he : ∀ (g : HyperoctGroup k) (x : U), e (g • x) = g • e x) :
    hyperoctEulerPoly k U = hyperoctEulerPoly k V := by
  simp only [hyperoctEulerPoly_def, weightMult_of_linearEquiv k e he]

/-- Weight multiplicity is additive under direct products of finite-dimensional representations. -/
theorem weightMult_prod (k : ℕ) (U : Type u) (V : Type v)
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction (HyperoctGroup k) V] [SMulCommClass ℝ (HyperoctGroup k) V]
    (I : Finset (Fin k)) :
    weightMult k (U × V) I = weightMult k U I + weightMult k V I := by
  let e : weightSubmodule k (U × V) I ≃ₗ[ℝ] weightSubmodule k U I × weightSubmodule k V I :=
    { toFun := fun w ↦ (⟨w.1.1, fun i ↦ congrArg Prod.fst (w.2 i)⟩,
        ⟨w.1.2, fun i ↦ congrArg Prod.snd (w.2 i)⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), fun i ↦ Prod.ext (p.1.2 i) (p.2.2 i)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [weightMult_def, weightMult_def, weightMult_def, e.finrank_eq, Module.finrank_prod]

/-- `hyperoctEulerPoly` is multiplicative on direct products of finite-dimensional
representations. -/
theorem hyperoctEulerPoly_prod (k : ℕ) (U : Type u) (V : Type v)
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [SMulCommClass ℝ (HyperoctGroup k) U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction (HyperoctGroup k) V] [SMulCommClass ℝ (HyperoctGroup k) V] :
    hyperoctEulerPoly k (U × V) = hyperoctEulerPoly k U * hyperoctEulerPoly k V := by
  simp only [hyperoctEulerPoly_def, weightMult_prod, pow_add, Finset.prod_mul_distrib]

/-- Weight multiplicity is additive over finite direct products `∀ a : α, U a`. -/
theorem weightMult_pi (k : ℕ) {α : Type u} [Fintype α] (U : α → Type v)
    [∀ a, AddCommGroup (U a)] [∀ a, Module ℝ (U a)] [∀ a, FiniteDimensional ℝ (U a)]
    [∀ a, DistribMulAction (HyperoctGroup k) (U a)]
    [∀ a, SMulCommClass ℝ (HyperoctGroup k) (U a)]
    (I : Finset (Fin k)) :
    weightMult k (∀ a : α, U a) I = ∑ a : α, weightMult k (U a) I := by
  let e : weightSubmodule k (∀ a : α, U a) I ≃ₗ[ℝ] (∀ a : α, weightSubmodule k (U a) I) :=
    { toFun := fun w a ↦ ⟨w.1 a, fun i ↦ congrFun (w.2 i) a⟩
      invFun := fun p ↦ ⟨fun a ↦ (p a).1, fun i ↦ funext fun a ↦ (p a).2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [weightMult_def, e.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- `hyperoctEulerPoly` is multiplicative over finite direct products `∀ a : α, U a`. -/
theorem hyperoctEulerPoly_pi (k : ℕ) {α : Type u} [Fintype α] (U : α → Type v)
    [∀ a, AddCommGroup (U a)] [∀ a, Module ℝ (U a)] [∀ a, FiniteDimensional ℝ (U a)]
    [∀ a, DistribMulAction (HyperoctGroup k) (U a)]
    [∀ a, SMulCommClass ℝ (HyperoctGroup k) (U a)] :
    hyperoctEulerPoly k (∀ a : α, U a) = ∏ a : α, hyperoctEulerPoly k (U a) := by
  simp only [hyperoctEulerPoly_def, weightMult_pi]
  have hpow : ∀ I : Finset (Fin k),
      (∑ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) ^
          (∑ a : α, weightMult k (U a) I) =
        ∏ a : α, (∑ i ∈ I, MvPolynomial.X i) ^ weightMult k (U a) I := fun I ↦ by
    rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [hpow]
  exact Finset.prod_comm

private lemma prod_coordSign_stiefelSignFlip {k : ℕ} (I : Finset (Fin k)) (i : Fin k) :
    (∏ x ∈ I, coordSign (stiefelSignFlip i) x) = if i ∈ I then -1 else 1 := by
  by_cases hi : i ∈ I
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ← Finset.mul_prod_erase I _ hi,
      coordSign_stiefelSignFlip_self, Finset.prod_eq_one, mul_one]
    intro x hx; exact coordSign_stiefelSignFlip_of_ne (Finset.mem_erase.mp hx).1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Finset.prod_eq_one]
    intro x hx; exact coordSign_stiefelSignFlip_of_ne (fun h ↦ hi (h ▸ hx))

private lemma eq_zero_of_stiefelSignFlip_subset_ne {k : ℕ} {I J : Finset (Fin k)} {c : ℝ}
    (hne : J ≠ I) (hact : ∀ i : Fin k, (if i ∈ J then (-1 : ℝ) else 1) * c =
      (if i ∈ I then (-1 : ℝ) else 1) * c) : c = 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin k, (i ∈ J) ≠ (i ∈ I) := by
    by_contra hall; push Not at hall; exact hne (Finset.ext fun i ↦ eq_iff_iff.mp (hall i))
  have h := hact i
  by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ I
  · exact absurd (eq_iff_iff.mpr ⟨fun _ ↦ h2, fun _ ↦ h1⟩) hi
  · simp only [h1, ↓reduceIte, h2] at h; linarith
  · simp only [h1, ↓reduceIte, h2] at h; linarith
  · exact absurd (eq_iff_iff.mpr ⟨fun h' ↦ absurd h' h1, fun h' ↦ absurd h' h2⟩) hi

private lemma weightMult_of_linearEquiv_stiefelSignFlip {k : ℕ} {U ι : Type*} [Fintype ι]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction (HyperoctGroup k) U]
    [SMulCommClass ℝ (HyperoctGroup k) U]
    (e : U ≃ₗ[ℝ] (ι → ℝ)) (w : ι → Finset (Fin k))
    (hact : ∀ (i : Fin k) (u : U) (x : ι),
      e (stiefelSignFlip i • u) x = (if i ∈ w x then (-1 : ℝ) else 1) * e u x)
    (I : Finset (Fin k)) :
    weightMult k U I = Fintype.card {x : ι // w x = I} := by
  let subEq : weightSubmodule k U I ≃ₗ[ℝ] ({x : ι // w x = I} → ℝ) :=
    { toFun := fun u x ↦ e u.1 x.1
      invFun := fun f ↦ ⟨e.symm (fun x ↦ if hx : w x = I then f ⟨x, hx⟩ else 0),
        mem_weightSubmodule_iff.mpr fun i ↦ e.injective (by
          ext x
          change e (stiefelSignFlip i • _) x = _
          rw [hact, map_smul, e.apply_symm_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hx : w x = I <;> simp [hx])⟩
      left_inv := fun u ↦ Subtype.ext (e.injective (by
        ext x
        rw [e.apply_symm_apply]
        by_cases hx : w x = I
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          refine (eq_zero_of_stiefelSignFlip_subset_ne hx fun i ↦ ?_).symm
          have h := congrFun (congrArg e (u.2 i)) x
          rw [← stiefelSignFlip_def] at h
          simpa only [hact, map_smul, Pi.smul_apply, smul_eq_mul] using h))
      right_inv := fun f ↦ by ext ⟨x, hx⟩; simp [e.apply_symm_apply, hx]
      map_add' := fun u₁ u₂ ↦ by ext x; simp
      map_smul' := fun c u ↦ by ext x; simp }
  rw [weightMult_def, subEq.finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Weight multiplicity of any finite `SignedSubsetRep k ι` at `I : Finset (Fin k)` equals the
cardinality of the fiber `{x : ι // SignedSubsetIndex.subset k x = I}`. -/
theorem weightMult_signedSubsetRep (k : ℕ) {ι : Type u} [Fintype ι] [SignedSubsetIndex k ι]
    (I : Finset (Fin k)) :
    weightMult k (SignedSubsetRep k ι) I =
      Fintype.card {x : ι // SignedSubsetIndex.subset (k := k) x = I} :=
  weightMult_of_linearEquiv_stiefelSignFlip (SignedSubsetRep.linearEquivFun k ι)
    (SignedSubsetIndex.subset (k := k)) (fun i a x ↦ by
      simp only [SignedSubsetRep.linearEquivFun, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, SignedSubsetRep.smul_val, right_stiefelSignFlip, inv_one,
        SignedSubsetIndex.permAct_one, prod_coordSign_stiefelSignFlip]) I

/-- Weight multiplicity of `SubsetSignRep k j` is `1` when `I.card = j` and `0` otherwise. -/
theorem weightMult_subsetSignRep (k j : ℕ) (I : Finset (Fin k)) :
    weightMult k (SubsetSignRep k j) I = if I.card = j then 1 else 0 := by
  rw [weightMult_signedSubsetRep]
  change Fintype.card {J : {K : Finset (Fin k) // K.card = j} // J.1 = I} =
    if I.card = j then 1 else 0
  by_cases hI : I.card = j
  · have hcard : Fintype.card {J : {K : Finset (Fin k) // K.card = j} // J.1 = I} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨⟨I, hI⟩, rfl⟩, fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl⟩
    simp [hI, hcard]
  · have : IsEmpty {J : {K : Finset (Fin k) // K.card = j} // J.1 = I} :=
      ⟨fun ⟨J, hJ⟩ ↦ hI (hJ ▸ J.2)⟩
    simp [hI]

/-- Weight multiplicity of `WalshRep m k n` is `m` when `1 ≤ I.card ∧ I.card ≤ n` and `0`
otherwise. -/
theorem weightMult_walshRep (m k n : ℕ) (I : Finset (Fin k)) :
    weightMult k (WalshRep m k n) I = if 1 ≤ I.card ∧ I.card ≤ n then m else 0 := by
  rw [weightMult_signedSubsetRep]
  change Fintype.card {p : Fin m × WalshIndex k n // p.2.val = I} =
    if 1 ≤ I.card ∧ I.card ≤ n then m else 0
  by_cases hI : 1 ≤ I.card ∧ I.card ≤ n
  · let e : {p : Fin m × WalshIndex k n // p.2.val = I} ≃ Fin m :=
      { toFun := fun p ↦ p.1.1
        invFun := fun r ↦ ⟨(r, ⟨I, hI.1, hI.2⟩), rfl⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (WalshIndex.ext p.2.symm))
        right_inv := fun _ ↦ rfl }
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hI h), Fintype.card_congr e, Fintype.card_fin]
  · have : IsEmpty {p : Fin m × WalshIndex k n // p.2.val = I} :=
      ⟨fun ⟨⟨_, J⟩, hJ⟩ ↦ hI (hJ ▸ ⟨J.one_le_card, J.card_le⟩)⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hI), Fintype.card_eq_zero]

/-- The Euler polynomial of `SubsetSignRep k j` equals
`PaperLib.MvPolynomial.subsetSumFactor k j`. -/
theorem hyperoctEulerPoly_subsetSignRep (k j : ℕ) :
    hyperoctEulerPoly k (SubsetSignRep k j) = PaperLib.MvPolynomial.subsetSumFactor k j := by
  rw [hyperoctEulerPoly_def, PaperLib.MvPolynomial.subsetSumFactor_def]
  simp_rw [weightMult_subsetSignRep]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun I : Finset (Fin k) ↦ I.card = j)]
  have h1 : (∏ I ∈ Finset.univ.filter (fun I : Finset (Fin k) ↦ I.card = j),
      (∑ i ∈ I, MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^
        (if I.card = j then 1 else 0)) =
      ∏ I ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∑ i ∈ I, MvPolynomial.X i := by
    rw [Finset.powersetCard_eq_filter]
    refine Finset.prod_congr rfl fun I hI ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hI).2 h), pow_one]
  have h2 : (∏ I ∈ Finset.univ.filter (fun I : Finset (Fin k) ↦ ¬ I.card = j),
      (∑ i ∈ I, MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^
        (if I.card = j then 1 else 0)) = 1 := Finset.prod_eq_one fun I hI ↦ by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hI).2), pow_zero]
  rw [h1, h2, mul_one]

/-! ### 5. Direct-sum decomposition of `WalshRep` and general block splitting -/

section PiSplitting

/-- Splitting a single coordinate `a₀ : α` out of a dependent product `∀ a : α, U a` as an
explicit equivalence. -/
def piSplitAtEquiv {α : Type u} [DecidableEq α] (U : α → Type v) (a₀ : α) :
    (∀ a : α, U a) ≃ U a₀ × (∀ a : {a : α // a ≠ a₀}, U a.1) where
  toFun f := (f a₀, fun a ↦ f a.1)
  invFun p a := if h : a = a₀ then h ▸ p.1 else p.2 ⟨a, h⟩
  left_inv f := funext fun a ↦ by
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := Prod.ext (by simp) (funext fun a ↦ by simp [a.2])

/-- Linear equivalence underlying `piSplitAtEquiv`. -/
def piSplitAtLinearEquiv {α : Type u} [DecidableEq α] (U : α → Type v)
    [∀ a, AddCommGroup (U a)] [∀ a, Module ℝ (U a)] (a₀ : α) :
    (∀ a : α, U a) ≃ₗ[ℝ] U a₀ × (∀ a : {a : α // a ≠ a₀}, U a.1) where
  toEquiv := piSplitAtEquiv U a₀
  map_add' _ _ := Prod.ext rfl (funext fun _ ↦ rfl)
  map_smul' _ _ := Prod.ext rfl (funext fun _ ↦ rfl)

/-- `piSplitAtEquiv` is continuous. -/
@[fun_prop]
theorem continuous_piSplitAtEquiv {α : Type u} [DecidableEq α] (U : α → Type v)
    [∀ a, TopologicalSpace (U a)] (a₀ : α) :
    Continuous (piSplitAtEquiv U a₀) :=
  (continuous_apply a₀).prodMk (continuous_pi fun a ↦ continuous_apply a.1)

private lemma piSplitAtEquiv_symm_apply {α : Type u} [DecidableEq α] (U : α → Type v) (a₀ : α)
    (p : U a₀ × (∀ a : {a : α // a ≠ a₀}, U a.1)) (a : α) :
    (piSplitAtEquiv U a₀).symm p a = if h : a = a₀ then h ▸ p.1 else p.2 ⟨a, h⟩ := rfl

/-- The inverse of `piSplitAtEquiv` is continuous. -/
@[fun_prop]
theorem continuous_piSplitAtEquiv_symm {α : Type u} [DecidableEq α] (U : α → Type v)
    [∀ a, TopologicalSpace (U a)] (a₀ : α) :
    Continuous (piSplitAtEquiv U a₀).symm := by
  refine continuous_pi fun a ↦ ?_
  by_cases h : a = a₀
  · subst h
    refine (continuous_fst :
      Continuous fun p : U a × (∀ b : {b : α // b ≠ a}, U b.1) ↦ p.1).congr fun p ↦ ?_
    rw [piSplitAtEquiv_symm_apply]
    split_ifs with h'
    · rfl
    · exact absurd rfl h'
  · refine ((continuous_apply ⟨a, h⟩).comp (continuous_snd :
      Continuous fun p : U a₀ × (∀ b : {b : α // b ≠ a₀}, U b.1) ↦ p.2)).congr fun p ↦ ?_
    rw [piSplitAtEquiv_symm_apply]
    split_ifs
    rfl

/-- `piSplitAtEquiv` is `HyperoctGroup k`-equivariant. -/
theorem piSplitAtEquiv_smul {k : ℕ} {α : Type u} [DecidableEq α] (U : α → Type v)
    [∀ a, SMul (HyperoctGroup k) (U a)] (a₀ : α) (g : HyperoctGroup k) (f : ∀ a : α, U a) :
    piSplitAtEquiv U a₀ (g • f) =
      (g • (piSplitAtEquiv U a₀ f).1, g • (piSplitAtEquiv U a₀ f).2) := by
  dsimp [piSplitAtEquiv]
  rfl

/-- `hyperoctEulerPoly` factors along splitting a single coordinate `a₀ : α` from `∀ a : α, U a`.
-/
theorem hyperoctEulerPoly_piSplitAt (k : ℕ) {α : Type u} [Finite α]
    (U : α → Type v)
    [∀ a, AddCommGroup (U a)] [∀ a, Module ℝ (U a)] [∀ a, FiniteDimensional ℝ (U a)]
    [∀ a, DistribMulAction (HyperoctGroup k) (U a)]
    [∀ a, SMulCommClass ℝ (HyperoctGroup k) (U a)]
    (a₀ : α) :
    hyperoctEulerPoly k (U a₀) * hyperoctEulerPoly k (∀ a : {a : α // a ≠ a₀}, U a.1) =
      hyperoctEulerPoly k (∀ a : α, U a) := by
  classical
  have := Fintype.ofFinite α
  rw [← hyperoctEulerPoly_prod]
  exact (hyperoctEulerPoly_of_linearEquiv k (piSplitAtLinearEquiv U a₀)
    (fun g f ↦ piSplitAtEquiv_smul U a₀ g f)).symm

end PiSplitting

namespace WalshRep

/-- Canonical direct-sum equivalence decomposing `WalshRep m k n` into
`Fin m → ∀ j : Finset.Icc 1 n, SubsetSignRep k j.1`. -/
def equivDirectSum (m k n : ℕ) :
    WalshRep m k n ≃ (Fin m → ∀ j : Finset.Icc 1 n, SubsetSignRep k j.1) where
  toFun a r j := ⟨fun I ↦ a.val (r, ⟨I.1, by have := Finset.mem_Icc.mp j.2; omega,
    by have := Finset.mem_Icc.mp j.2; omega⟩)⟩
  invFun b := ⟨fun (r, I) ↦
    (b r ⟨I.val.card, Finset.mem_Icc.mpr ⟨I.one_le_card, I.card_le⟩⟩).val ⟨I.val, rfl⟩⟩
  left_inv _ := SignedSubsetRep.ext (funext fun ⟨_, _⟩ ↦ rfl)
  right_inv _ := funext fun _ ↦ funext fun ⟨_, _⟩ ↦ SignedSubsetRep.ext (funext fun ⟨_, hI⟩ ↦ by
    cases hI; rfl)

/-- Coordinate evaluation of `WalshRep.equivDirectSum`. -/
@[simp, grind =]
theorem equivDirectSum_apply_val {m k n : ℕ} (a : WalshRep m k n) (r : Fin m)
    (j : Finset.Icc 1 n) (I : {I : Finset (Fin k) // I.card = j.1}) :
    (equivDirectSum m k n a r j).val I =
      a.val (r, ⟨I.1, (Finset.mem_Icc.mp j.2).1.trans I.2.ge,
        I.2.le.trans (Finset.mem_Icc.mp j.2).2⟩) :=
  (rfl)

/-- Real linear equivalence underlying `WalshRep.equivDirectSum`. -/
def linearEquivDirectSum (m k n : ℕ) :
    WalshRep m k n ≃ₗ[ℝ] (Fin m → ∀ j : Finset.Icc 1 n, SubsetSignRep k j.1) where
  toEquiv := equivDirectSum m k n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `WalshRep.equivDirectSum` is continuous. -/
@[fun_prop]
theorem continuous_equivDirectSum (m k n : ℕ) :
    Continuous (equivDirectSum m k n) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦
    SignedSubsetRep.continuous_mk_iff.mpr fun _ ↦ SignedSubsetRep.continuous_apply _

/-- The inverse of `WalshRep.equivDirectSum` is continuous. -/
@[fun_prop]
theorem continuous_equivDirectSum_symm (m k n : ℕ) :
    Continuous (equivDirectSum m k n).symm := by
  refine SignedSubsetRep.continuous_iff.mpr fun p ↦ ?_
  let j : ↥(Finset.Icc 1 n) :=
    ⟨p.2.val.card, Finset.mem_Icc.mpr ⟨p.2.one_le_card, p.2.card_le⟩⟩
  let I : {I : Finset (Fin k) // I.card = j.1} := ⟨p.2.val, rfl⟩
  exact (SignedSubsetRep.continuous_apply I).comp
    ((continuous_apply j).comp (continuous_apply p.1))

/-- `WalshRep.equivDirectSum` is `HyperoctGroup k`-equivariant. -/
theorem equivDirectSum_smul {m k n : ℕ} (g : HyperoctGroup k) (a : WalshRep m k n) :
    equivDirectSum m k n (g • a) = g • equivDirectSum m k n a := by
  ext r j I
  simp only [equivDirectSum_apply_val, SignedSubsetRep.smul_val, Pi.smul_apply]
  exact congrArg (_ * ·) (congrArg (fun J ↦ a.val (r, J)) (WalshIndex.ext rfl))

end WalshRep

/-- The Euler polynomial of `WalshRep m k n` equals
`(∏ j ∈ Finset.Icc 1 n, PaperLib.MvPolynomial.subsetSumFactor k j) ^ m`. -/
theorem hyperoctEulerPoly_walshRep (m k n : ℕ) :
    hyperoctEulerPoly k (WalshRep m k n) =
      (∏ j ∈ Finset.Icc 1 n, PaperLib.MvPolynomial.subsetSumFactor k j) ^ m := by
  rw [hyperoctEulerPoly_of_linearEquiv k (WalshRep.linearEquivDirectSum m k n)
    (fun g a ↦ WalshRep.equivDirectSum_smul g a), hyperoctEulerPoly_pi]
  simp_rw [hyperoctEulerPoly_pi, hyperoctEulerPoly_subsetSignRep]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Finset.prod_coe_sort (Finset.Icc 1 n) (PaperLib.MvPolynomial.subsetSumFactor k)

namespace WalshRep

private def equivProdCurry {m n : ℕ} {k : ℕ} :
    (Fin m → ∀ j : Finset.Icc 1 n, SubsetSignRep k j.1) ≃
      ∀ p : Fin m × Finset.Icc 1 n, SubsetSignRep k p.2.1 where
  toFun b p := b p.1 p.2
  invFun c r j := c (r, j)
  left_inv _ := rfl
  right_inv _ := rfl

private def linearEquivProdCurry (m k n : ℕ) :
    (Fin m → ∀ j : Finset.Icc 1 n, SubsetSignRep k j.1) ≃ₗ[ℝ]
      ∀ p : Fin m × Finset.Icc 1 n, SubsetSignRep k p.2.1 where
  toEquiv := equivProdCurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- General block-splitting equivalence separating an arbitrary `(r₀, j₀)`-subset block
`SubsetSignRep k j₀.1` from `WalshRep m k n`, with complementary direct sum
`∀ p : {p : Fin m × Finset.Icc 1 n // p ≠ (r₀, j₀)}, SubsetSignRep k p.1.2.1`. -/
def equivSplitBlock {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n) :
    WalshRep m k n ≃
      SubsetSignRep k j₀.1 ×
        (∀ p : {p : Fin m × Finset.Icc 1 n // p ≠ (r₀, j₀)}, SubsetSignRep k p.1.2.1) :=
  (equivDirectSum m k n).trans (equivProdCurry.trans (piSplitAtEquiv _ (r₀, j₀)))

/-- Real linear equivalence underlying `WalshRep.equivSplitBlock`. -/
def linearEquivSplitBlock {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n) :
    WalshRep m k n ≃ₗ[ℝ]
      SubsetSignRep k j₀.1 ×
        (∀ p : {p : Fin m × Finset.Icc 1 n // p ≠ (r₀, j₀)}, SubsetSignRep k p.1.2.1) :=
  (linearEquivDirectSum m k n).trans
    ((linearEquivProdCurry m k n).trans (piSplitAtLinearEquiv _ (r₀, j₀)))

/-- First-component coordinate evaluation of `WalshRep.equivSplitBlock`. -/
@[simp, grind =]
theorem equivSplitBlock_fst_val {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n)
    (a : WalshRep m k n) (I : {I : Finset (Fin k) // I.card = j₀.1}) :
    (equivSplitBlock r₀ j₀ a).1.val I =
      a.val (r₀, ⟨I.1, (Finset.mem_Icc.mp j₀.2).1.trans I.2.ge,
        I.2.le.trans (Finset.mem_Icc.mp j₀.2).2⟩) :=
  (rfl)

/-- Second-component coordinate evaluation of `WalshRep.equivSplitBlock`. -/
@[simp, grind =]
theorem equivSplitBlock_snd_val {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n)
    (a : WalshRep m k n) (p : {p : Fin m × Finset.Icc 1 n // p ≠ (r₀, j₀)})
    (I : {I : Finset (Fin k) // I.card = p.1.2.1}) :
    ((equivSplitBlock r₀ j₀ a).2 p).val I =
      a.val (p.1.1, ⟨I.1, (Finset.mem_Icc.mp p.1.2.2).1.trans I.2.ge,
        I.2.le.trans (Finset.mem_Icc.mp p.1.2.2).2⟩) :=
  (rfl)

/-- `WalshRep.equivSplitBlock` is continuous. -/
@[fun_prop]
theorem continuous_equivSplitBlock {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n) :
    Continuous (equivSplitBlock (m := m) (k := k) (n := n) r₀ j₀) := by
  have hcurry : Continuous (equivProdCurry (m := m) (n := n) (k := k)) :=
    continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  exact (continuous_piSplitAtEquiv _ (r₀, j₀)).comp (hcurry.comp (continuous_equivDirectSum m k n))

/-- The inverse of `WalshRep.equivSplitBlock` is continuous. -/
@[fun_prop]
theorem continuous_equivSplitBlock_symm {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n) :
    Continuous (equivSplitBlock (m := m) (k := k) (n := n) r₀ j₀).symm := by
  have hcurry : Continuous (equivProdCurry (m := m) (n := n) (k := k)).symm :=
    continuous_pi fun r ↦ continuous_pi fun j ↦ continuous_apply (r, j)
  exact (continuous_equivDirectSum_symm m k n).comp
    (hcurry.comp (continuous_piSplitAtEquiv_symm _ (r₀, j₀)))

/-- `WalshRep.equivSplitBlock` sends `a` to `0` iff `a = 0`. -/
theorem equivSplitBlock_eq_zero_iff {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n)
    (a : WalshRep m k n) :
    equivSplitBlock r₀ j₀ a = 0 ↔ a = 0 :=
  (linearEquivSplitBlock r₀ j₀).map_eq_zero_iff

/-- `WalshRep.equivSplitBlock` is `HyperoctGroup k`-equivariant. -/
theorem equivSplitBlock_smul {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n)
    (g : HyperoctGroup k) (a : WalshRep m k n) :
    equivSplitBlock r₀ j₀ (g • a) =
      (g • (equivSplitBlock r₀ j₀ a).1, g • (equivSplitBlock r₀ j₀ a).2) := by
  have hsmul : equivProdCurry (equivDirectSum m k n (g • a)) =
      g • equivProdCurry (equivDirectSum m k n a) := by
    rw [equivDirectSum_smul]
    rfl
  change piSplitAtEquiv _ (r₀, j₀) (equivProdCurry (equivDirectSum m k n (g • a))) = _
  rw [hsmul, piSplitAtEquiv_smul]
  rfl

end WalshRep

/-- Weight multiplicity of the complementary block representation after splitting `(r₀, j₀)` from
`WalshRep m k n`. -/
theorem weightMult_splitBlockComplement {m k n : ℕ} (r₀ : Fin m) (j₀ : Finset.Icc 1 n)
    (I : Finset (Fin k)) :
    weightMult k
        (∀ p : {p : Fin m × Finset.Icc 1 n // p ≠ (r₀, j₀)}, SubsetSignRep k p.1.2.1) I =
      if 1 ≤ I.card ∧ I.card ≤ n then (if I.card = j₀.1 then m - 1 else m) else 0 := by
  have hsum :
      weightMult k (SubsetSignRep k j₀.1) I +
        weightMult k
          (∀ p : {p : Fin m × Finset.Icc 1 n // p ≠ (r₀, j₀)}, SubsetSignRep k p.1.2.1) I =
      weightMult k (WalshRep m k n) I := by
    rw [← weightMult_prod]
    exact (weightMult_of_linearEquiv k (WalshRep.linearEquivSplitBlock r₀ j₀)
      (fun g a ↦ WalshRep.equivSplitBlock_smul r₀ j₀ g a) I).symm
  rw [weightMult_subsetSignRep, weightMult_walshRep] at hsum
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos r₀).ne'
  have hj₀ : 1 ≤ j₀.1 ∧ j₀.1 ≤ n := Finset.mem_Icc.mp j₀.2
  by_cases hI : 1 ≤ I.card ∧ I.card ≤ n <;> by_cases hcard : I.card = j₀.1 <;>
    simp [hI, hcard, hj₀.1, hj₀.2] at hsum ⊢ <;> omega

/-- General Euler polynomial factorization for splitting any `(r₀, j₀)`-subset block from
`WalshRep m k n`:
`Q_{k, j₀} * hyperoctEulerPoly k (complement) = (∏ j ∈ Icc 1 n, Q_{k, j}) ^ m`. -/
theorem subsetSumFactor_mul_hyperoctEulerPoly_splitBlock {m k n : ℕ}
    (r₀ : Fin m) (j₀ : Finset.Icc 1 n) :
    PaperLib.MvPolynomial.subsetSumFactor k j₀.1 *
        hyperoctEulerPoly k
          (∀ p : {p : Fin m × Finset.Icc 1 n // p ≠ (r₀, j₀)}, SubsetSignRep k p.1.2.1) =
      (∏ j ∈ Finset.Icc 1 n, PaperLib.MvPolynomial.subsetSumFactor k j) ^ m := by
  rw [← hyperoctEulerPoly_subsetSignRep k j₀.1, ← hyperoctEulerPoly_prod,
    ← hyperoctEulerPoly_of_linearEquiv k (WalshRep.linearEquivSplitBlock r₀ j₀)
      (fun g a ↦ WalshRep.equivSplitBlock_smul r₀ j₀ g a),
    hyperoctEulerPoly_walshRep]

end PaperLib.Topology.BorsukUlam
