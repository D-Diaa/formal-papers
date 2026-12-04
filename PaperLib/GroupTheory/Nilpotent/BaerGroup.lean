module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Abel

/-!
# Baer Groups of Alternating Bilinear Maps, Central Squares, and Rigidity

For a commutative ring $R$ in which $2$ is invertible, $R$-modules $V$ and $W$, and an alternating
$R$-bilinear map $b : V \times V \to W$ ($b(u, u) = 0$ for all $u \in V$), the **Baer group**
$G(b) = \mathrm{BaerGroup}(b)$ is the set $V \times W$ equipped with the multiplication
$$
  (u_1, w_1) \cdot (u_2, w_2) = (u_1 + u_2,\; w_1 + w_2 + \tfrac{1}{2} b(u_1, u_2)).
$$
This module establishes the group structure, power and commutator laws, identification of the
center and commutator subgroup with the $z$-axis $\{(0, w) \mid w \in W\}$, two-step nilpotency
and exact nilpotency class $2$, $p$-group and prime-exponent properties over
$\mathbb{Z}/p\mathbb{Z}$,
identification of central products and central squares with orthogonal sums $b_1 \oplus b_2$,
isomorphism descent via intertwining linear equivalences over $\mathbb{Z}/p\mathbb{Z}$, and the
explicit equivalence with `TauCeti.HeisenbergGroup` under standard Lean axioms.

## Main declarations

- `LinearMap.orthogonalSum`, `LinearMap.orthogonalSum_alt`,
  `LinearMap.separatingLeft_orthogonalSum_iff`, `LinearMap.span_range_orthogonalSum_eq_sup`:
  orthogonal direct sum of two $W$-valued bilinear maps on $V_1 \times V_2$.
- `Group.BaerGroup`, `Group.BaerGroup.equivProd`, `Group.BaerGroup.instGroup`,
  `Group.BaerGroup.pow_eq`, `Group.BaerGroup.zpow_eq`, `Group.BaerGroup.commutatorElement_eq`,
  `Group.BaerGroup.inv_mul_inv_mul_mul_eq`: carrier, group law, integral power laws, and
  commutator formulas for $\mathrm{BaerGroup}(b)$.
- `Group.BaerGroup.fstHom`, `Group.BaerGroup.zAxis`, `Group.BaerGroup.zAxisInclusion`,
  `Group.BaerGroup.zAxisMulEquiv`, `Group.BaerGroup.quotientZAxisMulEquiv`,
  `Group.BaerGroup.center_eq_zAxis`, `Group.BaerGroup.commutator_eq_zAxis`,
  `Group.BaerGroup.commutator_le_center`, `Group.BaerGroup.isNilpotent`,
  `Group.BaerGroup.nilpotencyClass_le_two`, `Group.BaerGroup.nilpotencyClass_eq_two`:
  central and commutator structure and two-step nilpotency.
- `Group.BaerGroup.invertibleTwoOfOdd`, `Group.BaerGroup.invertibleTwoOfPrimeNeTwo`,
  `Group.BaerGroup.pow_p_eq_one`, `Group.BaerGroup.isPGroup`, `Group.BaerGroup.exponent_dvd`,
  `Group.BaerGroup.exponent_eq`: $p$-group and exponent-$p$ theorems over $\mathbb{Z}/p\mathbb{Z}$.
- `Group.BaerGroup.centralProdZAxisDiag`, `Group.BaerGroup.centralProdZAxisMulEquiv`,
  `Group.BaerGroup.centralSquareZAxisMulEquiv`, `Group.BaerGroup.centralSquareMulEquiv`:
  central product and central square equivalences with orthogonal sums.
- `Group.BaerGroup.mulEquivOfLinearEquiv`, `Group.BaerGroup.exists_linearEquiv_intertwining`,
  `Group.BaerGroup.exists_linearEquiv_intertwining_of_span_eq_top`: isomorphism induction and
  descent to intertwining $(\mathbb{Z}/p\mathbb{Z})$-linear equivalences.
- `Group.BaerGroup.heisenbergBilin`, `Group.BaerGroup.heisenbergMulEquiv`,
  `Group.BaerGroup.exists_nontrivial_baerGroup_zmod_three`,
  `Group.BaerGroup.not_nilpotencyClass_eq_two_zero_witness`,
  `Group.BaerGroup.separatingLeft_not_commutator_eq_zAxis_witness`: Heisenberg comparison and
  positive/negative sharpness witnesses.
-/

public section

open scoped commutatorElement

namespace LinearMap

section OrthogonalSum

variable {R V₁ V₂ W : Type*} [CommSemiring R] [AddCommMonoid V₁] [AddCommMonoid V₂]
  [AddCommMonoid W] [Module R V₁] [Module R V₂] [Module R W]

/-- Orthogonal direct sum $b_1 \oplus b_2 : (V_1 \times V_2) \to (V_1 \times V_2) \to W$ of two
$W$-valued $R$-bilinear maps, defined by
$(b_1 \oplus b_2)((u_1, u_2), (v_1, v_2)) = b_1(u_1, v_1) + b_2(u_2, v_2)$. -/
def orthogonalSum (b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W) (b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W) :
    (V₁ × V₂) →ₗ[R] (V₁ × V₂) →ₗ[R] W :=
  (b₁.compl₂ (LinearMap.fst R V₁ V₂)).comp (LinearMap.fst R V₁ V₂) +
    (b₂.compl₂ (LinearMap.snd R V₁ V₂)).comp (LinearMap.snd R V₁ V₂)

/-- Definitional unfolding of `LinearMap.orthogonalSum`. -/
theorem orthogonalSum_def (b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W) (b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W) :
    b₁.orthogonalSum b₂ =
      (b₁.compl₂ (LinearMap.fst R V₁ V₂)).comp (LinearMap.fst R V₁ V₂) +
        (b₂.compl₂ (LinearMap.snd R V₁ V₂)).comp (LinearMap.snd R V₁ V₂) := by
  rw [orthogonalSum]

/-- Evaluation formula for `LinearMap.orthogonalSum`. -/
@[simp, grind =]
theorem orthogonalSum_apply (b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W) (b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W)
    (u v : V₁ × V₂) : b₁.orthogonalSum b₂ u v = b₁ u.1 v.1 + b₂ u.2 v.2 := by
  rw [orthogonalSum_def]
  rfl

/-- The orthogonal direct sum of two alternating bilinear maps is alternating. -/
theorem orthogonalSum_alt {b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W} {b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W}
    (hb₁ : ∀ u : V₁, b₁ u u = 0) (hb₂ : ∀ v : V₂, b₂ v v = 0) :
    ∀ uv : V₁ × V₂, b₁.orthogonalSum b₂ uv uv = 0 := fun uv ↦ by
  rw [orthogonalSum_apply, hb₁, hb₂, add_zero]

/-- `LinearMap.IsAlt` is preserved by `LinearMap.orthogonalSum`. -/
theorem IsAlt.orthogonalSum {b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W} {b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W}
    (hb₁ : b₁.IsAlt) (hb₂ : b₂.IsAlt) : (b₁.orthogonalSum b₂).IsAlt :=
  orthogonalSum_alt hb₁ hb₂

/-- The orthogonal direct sum $b_1 \oplus b_2$ is left-separating if and only if both $b_1$ and
$b_2$ are left-separating. -/
@[simp]
theorem separatingLeft_orthogonalSum_iff {b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W}
    {b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W} :
    (b₁.orthogonalSum b₂).SeparatingLeft ↔ b₁.SeparatingLeft ∧ b₂.SeparatingLeft := by
  refine ⟨fun h ↦ ⟨fun u₁ hu₁ ↦ ?_, fun u₂ hu₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ⟨u₁, u₂⟩ huv ↦ ?_⟩
  · have hz := h (u₁, 0) fun v ↦ by simp [hu₁ v.1]
    exact congrArg Prod.fst hz
  · have hz := h (0, u₂) fun v ↦ by simp [hu₂ v.2]
    exact congrArg Prod.snd hz
  · have hu₁ : u₁ = 0 := h₁ u₁ fun v₁ ↦ by simpa using huv (v₁, 0)
    have hu₂ : u₂ = 0 := h₂ u₂ fun v₂ ↦ by simpa using huv (0, v₂)
    exact Prod.ext hu₁ hu₂

/-- The submodule of $W$ spanned by the image of $b_1 \oplus b_2$ equals the supremum of the
submodules spanned by the images of $b_1$ and $b_2$. -/
theorem span_range_orthogonalSum_eq_sup (b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W)
    (b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W) :
    Submodule.span R (Set.range (Function.uncurry fun u v ↦ b₁.orthogonalSum b₂ u v)) =
      Submodule.span R (Set.range (Function.uncurry fun u v ↦ b₁ u v)) ⊔
        Submodule.span R (Set.range (Function.uncurry fun u v ↦ b₂ u v)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨(u₁, v₁), rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨(u₂, v₂), rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨⟨u₁, v₁⟩, rfl⟩
    refine Submodule.subset_span ⟨((u₁, 0), (v₁, 0)), ?_⟩
    simp
  · rw [Submodule.span_le]
    rintro _ ⟨⟨u₂, v₂⟩, rfl⟩
    refine Submodule.subset_span ⟨((0, u₂), (0, v₂)), ?_⟩
    simp

end OrthogonalSum

end LinearMap

namespace Group

/-- The **Baer group** $\mathrm{BaerGroup}(b)$ associated to an alternating $R$-bilinear map
$b : V \to V \to W$ over a commutative ring $R$ with $2$ invertible, having underlying set
$V \times W$ and multiplication
$(u_1, w_1) \cdot (u_2, w_2) = (u_1 + u_2,\; w_1 + w_2 + \tfrac{1}{2} b(u_1, u_2))$. -/
@[ext]
structure BaerGroup {R V W : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (b : V →ₗ[R] V →ₗ[R] W)
    (hb : ∀ u : V, b u u = 0) where
  /-- The base (abelianization) coordinate in $V$. -/
  fst : V
  /-- The central (commutator) coordinate in $W$. -/
  snd : W

namespace BaerGroup

section Basic

variable {R V W : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {b : V →ₗ[R] V →ₗ[R] W} {hb : ∀ u : V, b u u = 0}

/-- Canonical bijection between `Group.BaerGroup b hb` and `V × W`. -/
def equivProd (b : V →ₗ[R] V →ₗ[R] W) (hb : ∀ u : V, b u u = 0) :
    BaerGroup b hb ≃ V × W where
  toFun g := (g.fst, g.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Group.BaerGroup.equivProd`. -/
theorem equivProd_def :
    (equivProd b hb : BaerGroup b hb ≃ V × W) =
      { toFun := fun g ↦ (g.fst, g.snd)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by
  rw [equivProd]

/-- Applying `Group.BaerGroup.equivProd` extracts `(g.fst, g.snd)`. -/
@[simp, grind =]
theorem equivProd_apply (g : BaerGroup b hb) : equivProd b hb g = (g.fst, g.snd) := by
  rw [equivProd]
  rfl

/-- Applying `(Group.BaerGroup.equivProd b hb).symm` builds `⟨p.1, p.2⟩`. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : V × W) : (equivProd b hb).symm p = ⟨p.1, p.2⟩ := by
  rw [equivProd]
  rfl

instance instFintype [Fintype V] [Fintype W] : Fintype (BaerGroup b hb) :=
  Fintype.ofEquiv _ (equivProd b hb).symm

instance instFinite [Finite V] [Finite W] : Finite (BaerGroup b hb) :=
  Finite.of_equiv _ (equivProd b hb).symm

/-- Cardinality of `Group.BaerGroup b hb` as the product `Nat.card V * Nat.card W`. -/
theorem natCard_eq : Nat.card (BaerGroup b hb) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (equivProd b hb), Nat.card_prod]

instance instNontrivialOfFst [Nontrivial V] : Nontrivial (BaerGroup b hb) :=
  let ⟨u₁, u₂, hu⟩ := exists_pair_ne V
  ⟨⟨⟨u₁, 0⟩, ⟨u₂, 0⟩, fun h ↦ hu (congrArg BaerGroup.fst h)⟩⟩

instance instNontrivialOfSnd [Nontrivial W] : Nontrivial (BaerGroup b hb) :=
  let ⟨w₁, w₂, hw⟩ := exists_pair_ne W
  ⟨⟨⟨0, w₁⟩, ⟨0, w₂⟩, fun h ↦ hw (congrArg BaerGroup.snd h)⟩⟩

/-- `Group.BaerGroup b hb` is nontrivial if and only if $V$ or $W$ is nontrivial. -/
theorem nontrivial_iff : Nontrivial (BaerGroup b hb) ↔ Nontrivial V ∨ Nontrivial W := by
  refine ⟨fun ⟨g₁, g₂, hg⟩ ↦ ?_, ?_⟩
  · by_cases hfst : g₁.fst = g₂.fst
    · exact Or.inr ⟨⟨g₁.snd, g₂.snd, fun hsnd ↦ hg (BaerGroup.ext hfst hsnd)⟩⟩
    · exact Or.inl ⟨⟨g₁.fst, g₂.fst, hfst⟩⟩
  · rintro (_ | _)
    · exact inferInstance
    · exact inferInstance

private lemma invOf_two_add_invOf_two : ⅟(2 : R) + ⅟(2 : R) = 1 := by
  calc
    ⅟(2 : R) + ⅟(2 : R) = (1 + 1 : R) * ⅟(2 : R) := by rw [add_mul, one_mul]
    _ = (2 : R) * ⅟(2 : R) := by norm_num
    _ = 1 := mul_invOf_self 2

omit [Invertible (2 : R)] in
private lemma alt_neg (hb : ∀ u : V, b u u = 0) (u v : V) : b v u = -b u v :=
  ((LinearMap.IsAlt.neg (B := b) hb u v)).symm

instance instOne : One (BaerGroup b hb) where
  one := ⟨0, 0⟩

instance instInv : Inv (BaerGroup b hb) where
  inv g := ⟨-g.fst, -g.snd⟩

instance instMul : Mul (BaerGroup b hb) where
  mul g₁ g₂ :=
    ⟨g₁.fst + g₂.fst, g₁.snd + g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst⟩

/-- The first coordinate of `1 : BaerGroup b hb` is `0`. -/
@[simp, grind =]
theorem one_fst : (1 : BaerGroup b hb).fst = 0 :=
  rfl

/-- The second coordinate of `1 : BaerGroup b hb` is `0`. -/
@[simp, grind =]
theorem one_snd : (1 : BaerGroup b hb).snd = 0 :=
  rfl

/-- Definitional unfolding of `1 : BaerGroup b hb`. -/
theorem one_def : (1 : BaerGroup b hb) = ⟨0, 0⟩ :=
  rfl

/-- The first coordinate of `g⁻¹` in `BaerGroup b hb` is `-g.fst`. -/
@[simp, grind =]
theorem inv_fst (g : BaerGroup b hb) : g⁻¹.fst = -g.fst :=
  rfl

/-- The second coordinate of `g⁻¹` in `BaerGroup b hb` is `-g.snd`. -/
@[simp, grind =]
theorem inv_snd (g : BaerGroup b hb) : g⁻¹.snd = -g.snd :=
  rfl

/-- Definitional unfolding of `g⁻¹` in `BaerGroup b hb`. -/
theorem inv_def (g : BaerGroup b hb) : g⁻¹ = ⟨-g.fst, -g.snd⟩ :=
  rfl

/-- The first coordinate of `g₁ * g₂` in `BaerGroup b hb` is `g₁.fst + g₂.fst`. -/
@[simp, grind =]
theorem mul_fst (g₁ g₂ : BaerGroup b hb) : (g₁ * g₂).fst = g₁.fst + g₂.fst :=
  rfl

/-- The second coordinate of `g₁ * g₂` in `BaerGroup b hb` is
`g₁.snd + g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst`. -/
@[simp, grind =]
theorem mul_snd (g₁ g₂ : BaerGroup b hb) :
    (g₁ * g₂).snd = g₁.snd + g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst :=
  rfl

/-- Definitional unfolding of `g₁ * g₂` in `BaerGroup b hb`. -/
theorem mul_def (g₁ g₂ : BaerGroup b hb) :
    g₁ * g₂ = ⟨g₁.fst + g₂.fst, g₁.snd + g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst⟩ :=
  rfl

/-- Product of explicit pairs in `BaerGroup b hb`. -/
theorem mk_mul_mk (u₁ u₂ : V) (w₁ w₂ : W) :
    (⟨u₁, w₁⟩ : BaerGroup b hb) * ⟨u₂, w₂⟩ =
      ⟨u₁ + u₂, w₁ + w₂ + (⅟(2 : R)) • b u₁ u₂⟩ :=
  rfl

instance instGroup : Group (BaerGroup b hb) where
  mul_assoc g₁ g₂ g₃ := by
    refine BaerGroup.ext (add_assoc _ _ _) ?_
    simp only [mul_snd, mul_fst, map_add, LinearMap.add_apply, smul_add]
    abel
  one_mul g := by
    refine BaerGroup.ext (zero_add _) ?_
    simp
  mul_one g := by
    refine BaerGroup.ext (add_zero _) ?_
    simp
  inv_mul_cancel g := by
    refine BaerGroup.ext (neg_add_cancel _) ?_
    simp [hb g.fst]

/-- Natural power formula in `BaerGroup b hb`: `g ^ n = ⟨n • g.fst, n • g.snd⟩`. -/
theorem pow_eq (g : BaerGroup b hb) (n : ℕ) : g ^ n = ⟨n • g.fst, n • g.snd⟩ := by
  induction n with
  | zero =>
    refine BaerGroup.ext ?_ ?_ <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    refine BaerGroup.ext (succ_nsmul g.fst n).symm ?_
    have hbn : b (n • g.fst) g.fst = 0 := by
      rw [← Nat.cast_smul_eq_nsmul R n g.fst, map_smul, LinearMap.smul_apply, hb g.fst, smul_zero]
    change n • g.snd + g.snd + (⅟(2 : R)) • b (n • g.fst) g.fst = (n + 1) • g.snd
    rw [hbn, smul_zero, add_zero, succ_nsmul]

/-- The first coordinate of `g ^ n` (`n : ℕ`) in `BaerGroup b hb` is `n • g.fst`. -/
@[simp, grind =]
theorem pow_fst (g : BaerGroup b hb) (n : ℕ) : (g ^ n).fst = n • g.fst := by
  rw [pow_eq]

/-- The second coordinate of `g ^ n` (`n : ℕ`) in `BaerGroup b hb` is `n • g.snd`. -/
@[simp, grind =]
theorem pow_snd (g : BaerGroup b hb) (n : ℕ) : (g ^ n).snd = n • g.snd := by
  rw [pow_eq]

/-- Integer power formula in `BaerGroup b hb`: `g ^ k = ⟨k • g.fst, k • g.snd⟩`. -/
theorem zpow_eq (g : BaerGroup b hb) (k : ℤ) : g ^ k = ⟨k • g.fst, k • g.snd⟩ := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, pow_eq]
    refine BaerGroup.ext (natCast_zsmul g.fst n).symm (natCast_zsmul g.snd n).symm
  | negSucc n =>
    rw [zpow_negSucc, pow_eq, inv_def]
    refine BaerGroup.ext (negSucc_zsmul g.fst n).symm (negSucc_zsmul g.snd n).symm

/-- The first coordinate of `g ^ k` (`k : ℤ`) in `BaerGroup b hb` is `k • g.fst`. -/
@[simp, grind =]
theorem zpow_fst (g : BaerGroup b hb) (k : ℤ) : (g ^ k).fst = k • g.fst := by
  rw [zpow_eq]

/-- The second coordinate of `g ^ k` (`k : ℤ`) in `BaerGroup b hb` is `k • g.snd`. -/
@[simp, grind =]
theorem zpow_snd (g : BaerGroup b hb) (k : ℤ) : (g ^ k).snd = k • g.snd := by
  rw [zpow_eq]

private lemma smul_invOf_two_add_smul_invOf_two (w : W) :
    (⅟(2 : R)) • w + (⅟(2 : R)) • w = w := by
  rw [← add_smul, invOf_two_add_invOf_two (R := R), one_smul]

/-- Commutator formula in `BaerGroup b hb`: `⁅g₁, g₂⁆ = ⟨0, b g₁.fst g₂.fst⟩`. -/
theorem commutatorElement_eq (g₁ g₂ : BaerGroup b hb) :
    ⁅g₁, g₂⁆ = ⟨0, b g₁.fst g₂.fst⟩ := by
  rw [commutatorElement_def, show g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = (g₁ * g₂) * (g₁⁻¹ * g₂⁻¹) by group]
  refine BaerGroup.ext (by simp only [mul_fst, inv_fst]; abel) ?_
  have hzero : b (g₁.fst + g₂.fst) (-g₁.fst + -g₂.fst) = 0 := by
    rw [← neg_add g₁.fst g₂.fst, map_neg, hb, neg_zero]
  simp only [mul_snd, mul_fst, inv_fst, inv_snd, map_neg, LinearMap.neg_apply, neg_neg, hzero,
    smul_zero, add_zero]
  have hcancel :
      g₁.snd + g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst +
          (-g₁.snd + -g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst) =
        (⅟(2 : R)) • b g₁.fst g₂.fst + (⅟(2 : R)) • b g₁.fst g₂.fst := by
    abel
  rw [hcancel, smul_invOf_two_add_smul_invOf_two]

/-- The first coordinate of `⁅g₁, g₂⁆` in `BaerGroup b hb` is `0`. -/
@[simp, grind =]
theorem commutatorElement_fst (g₁ g₂ : BaerGroup b hb) : ⁅g₁, g₂⁆.fst = 0 := by
  rw [commutatorElement_eq]

/-- The second coordinate of `⁅g₁, g₂⁆` in `BaerGroup b hb` is `b g₁.fst g₂.fst`. -/
@[simp, grind =]
theorem commutatorElement_snd (g₁ g₂ : BaerGroup b hb) : ⁅g₁, g₂⁆.snd = b g₁.fst g₂.fst := by
  rw [commutatorElement_eq]

/-- Reverse commutator convention `g₁⁻¹ * g₂⁻¹ * g₁ * g₂ = ⟨0, b g₁.fst g₂.fst⟩`. -/
theorem inv_mul_inv_mul_mul_eq (g₁ g₂ : BaerGroup b hb) :
    g₁⁻¹ * g₂⁻¹ * g₁ * g₂ = ⟨0, b g₁.fst g₂.fst⟩ := by
  rw [show g₁⁻¹ * g₂⁻¹ * g₁ * g₂ = (g₁⁻¹ * g₂⁻¹) * (g₁ * g₂) by group]
  refine BaerGroup.ext (by simp only [mul_fst, inv_fst]; abel) ?_
  have hzero : b (-g₁.fst + -g₂.fst) (g₁.fst + g₂.fst) = 0 := by
    rw [← neg_add g₁.fst g₂.fst, map_neg, LinearMap.neg_apply, hb, neg_zero]
  simp only [mul_snd, mul_fst, inv_fst, inv_snd, map_neg, LinearMap.neg_apply, neg_neg, hzero,
    smul_zero, add_zero]
  have hcancel :
      -g₁.snd + -g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst +
          (g₁.snd + g₂.snd + (⅟(2 : R)) • b g₁.fst g₂.fst) =
        (⅟(2 : R)) • b g₁.fst g₂.fst + (⅟(2 : R)) • b g₁.fst g₂.fst := by
    abel
  rw [hcancel, smul_invOf_two_add_smul_invOf_two]

end Basic

section Structure

variable {R V W : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (b : V →ₗ[R] V →ₗ[R] W) (hb : ∀ u : V, b u u = 0)

/-- The canonical projection `BaerGroup b hb →* Multiplicative V` onto the first coordinate. -/
def fstHom : BaerGroup b hb →* Multiplicative V where
  toFun g := Multiplicative.ofAdd g.fst
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Group.BaerGroup.fstHom`. -/
theorem fstHom_def :
    (fstHom b hb : BaerGroup b hb → Multiplicative V) = fun g ↦ Multiplicative.ofAdd g.fst := by
  rw [fstHom]
  rfl

/-- Evaluation of `Group.BaerGroup.fstHom`. -/
@[simp, grind =]
theorem fstHom_apply (g : BaerGroup b hb) : fstHom b hb g = Multiplicative.ofAdd g.fst := by
  rw [fstHom]
  rfl

/-- `Group.BaerGroup.fstHom` is surjective. -/
theorem fstHom_surjective : Function.Surjective (fstHom b hb) := fun v ↦
  ⟨⟨Multiplicative.toAdd v, 0⟩, by simp⟩

/-- The $z$-axis subgroup `{(0, w) | w : W}` of `Group.BaerGroup b hb`. -/
def zAxis : Subgroup (BaerGroup b hb) where
  carrier := {g | g.fst = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g₁ g₂ hg₁ hg₂
    rw [Set.mem_ofPred_eq] at hg₁ hg₂ ⊢
    rw [mul_fst, hg₁, hg₂, add_zero]
  inv_mem' := by
    intro g hg
    rw [Set.mem_ofPred_eq] at hg ⊢
    rw [inv_fst, hg, neg_zero]

/-- Membership characterization for `Group.BaerGroup.zAxis`. -/
@[simp, grind =]
theorem mem_zAxis_iff {b : V →ₗ[R] V →ₗ[R] W} {hb : ∀ u : V, b u u = 0}
    {g : BaerGroup b hb} : g ∈ zAxis b hb ↔ g.fst = 0 := by
  rw [zAxis]
  rfl

/-- The kernel of `Group.BaerGroup.fstHom` equals `Group.BaerGroup.zAxis`. -/
@[simp]
theorem ker_fstHom_eq_zAxis : (fstHom b hb).ker = zAxis b hb := by
  ext g
  simp [MonoidHom.mem_ker, fstHom_apply]

/-- The $z$-axis subgroup `Group.BaerGroup.zAxis` is always central in `BaerGroup b hb`. -/
theorem zAxis_le_center : zAxis b hb ≤ Subgroup.center (BaerGroup b hb) := by
  intro g hg
  rw [mem_zAxis_iff] at hg
  rw [Subgroup.mem_center_iff]
  intro h
  refine BaerGroup.ext ?_ ?_ <;> simp [hg, add_comm]

/-- `Group.BaerGroup.zAxis` is a normal subgroup of `BaerGroup b hb`. -/
instance instNormalZAxis : (zAxis b hb).Normal :=
  Subgroup.normal_of_le_center (zAxis_le_center b hb)

/-- Canonical central inclusion `Multiplicative W →* BaerGroup b hb` sending `w ↦ ⟨0, w⟩`. -/
def zAxisInclusion : Multiplicative W →* BaerGroup b hb where
  toFun w := ⟨0, Multiplicative.toAdd w⟩
  map_one' := rfl
  map_mul' _ _ := by
    refine BaerGroup.ext ?_ ?_ <;> simp

/-- Definitional unfolding of `Group.BaerGroup.zAxisInclusion`. -/
theorem zAxisInclusion_def :
    (zAxisInclusion b hb : Multiplicative W → BaerGroup b hb) =
      fun w ↦ ⟨0, Multiplicative.toAdd w⟩ := by
  rw [zAxisInclusion]
  rfl

/-- The first coordinate of `zAxisInclusion b hb w` is `0`. -/
@[simp, grind =]
theorem zAxisInclusion_fst (w : Multiplicative W) : (zAxisInclusion b hb w).fst = 0 := by
  rw [zAxisInclusion]
  rfl

/-- The second coordinate of `zAxisInclusion b hb w` is `Multiplicative.toAdd w`. -/
@[simp, grind =]
theorem zAxisInclusion_snd (w : Multiplicative W) :
    (zAxisInclusion b hb w).snd = Multiplicative.toAdd w := by
  rw [zAxisInclusion]
  rfl

/-- `Group.BaerGroup.zAxisInclusion` is injective. -/
theorem zAxisInclusion_injective : Function.Injective (zAxisInclusion b hb) := by
  intro w₁ w₂ h
  exact Multiplicative.toAdd.injective (by simpa using congrArg BaerGroup.snd h)

/-- The range of `Group.BaerGroup.zAxisInclusion` is `Group.BaerGroup.zAxis`. -/
@[simp]
theorem range_zAxisInclusion : (zAxisInclusion b hb).range = zAxis b hb := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [mem_zAxis_iff, zAxisInclusion_fst]
  · intro g hg
    rw [mem_zAxis_iff] at hg
    refine ⟨Multiplicative.ofAdd g.snd, BaerGroup.ext (by simp [hg]) (by simp)⟩

/-- Canonical multiplicative isomorphism `Multiplicative W ≃* zAxis b hb`. -/
def zAxisMulEquiv : Multiplicative W ≃* ↥(zAxis b hb) where
  toFun w := ⟨zAxisInclusion b hb w, (mem_zAxis_iff).mpr (zAxisInclusion_fst b hb w)⟩
  invFun g := Multiplicative.ofAdd g.1.snd
  left_inv _ := by simp
  right_inv g := Subtype.ext (BaerGroup.ext (by simp [((mem_zAxis_iff).mp g.2)]) (by simp))
  map_mul' _ _ := Subtype.ext (map_mul (zAxisInclusion b hb) _ _)

/-- Definitional unfolding of `Group.BaerGroup.zAxisMulEquiv`. -/
theorem zAxisMulEquiv_def :
    (zAxisMulEquiv b hb : Multiplicative W → ↥(zAxis b hb)) =
      fun w ↦ ⟨zAxisInclusion b hb w, (mem_zAxis_iff).mpr (zAxisInclusion_fst b hb w)⟩ := by
  rw [zAxisMulEquiv]
  rfl

/-- Evaluation of `Group.BaerGroup.zAxisMulEquiv`. -/
@[simp, grind =]
theorem zAxisMulEquiv_apply (w : Multiplicative W) :
    (zAxisMulEquiv b hb w : BaerGroup b hb) = ⟨0, Multiplicative.toAdd w⟩ := by
  rw [zAxisMulEquiv]
  exact BaerGroup.ext (zAxisInclusion_fst b hb w) (zAxisInclusion_snd b hb w)

/-- Evaluation of `(Group.BaerGroup.zAxisMulEquiv b hb).symm`. -/
@[simp, grind =]
theorem zAxisMulEquiv_symm_apply (g : ↥(zAxis b hb)) :
    (zAxisMulEquiv b hb).symm g = Multiplicative.ofAdd g.1.snd := by
  rw [zAxisMulEquiv]
  rfl

/-- Canonical quotient isomorphism `BaerGroup b hb ⧸ zAxis b hb ≃* Multiplicative V`. -/
noncomputable def quotientZAxisMulEquiv :
    BaerGroup b hb ⧸ zAxis b hb ≃* Multiplicative V :=
  QuotientGroup.liftEquiv (zAxis b hb) (fstHom_surjective b hb) (ker_fstHom_eq_zAxis b hb).symm

/-- Evaluation of `Group.BaerGroup.quotientZAxisMulEquiv` on a quotient coset. -/
@[simp, grind =]
theorem quotientZAxisMulEquiv_mk (g : BaerGroup b hb) :
    quotientZAxisMulEquiv b hb (g : BaerGroup b hb ⧸ zAxis b hb) =
      Multiplicative.ofAdd g.fst := by
  rw [quotientZAxisMulEquiv, QuotientGroup.liftEquiv_mk, fstHom_apply]

/-- Evaluation of `(Group.BaerGroup.quotientZAxisMulEquiv b hb).symm`. -/
@[simp, grind =]
theorem quotientZAxisMulEquiv_symm_apply (v : Multiplicative V) :
    (quotientZAxisMulEquiv b hb).symm v =
      (⟨Multiplicative.toAdd v, 0⟩ : BaerGroup b hb) := by
  apply (quotientZAxisMulEquiv b hb).injective
  rw [MulEquiv.apply_symm_apply]
  change (quotientZAxisMulEquiv b hb)
      ((⟨Multiplicative.toAdd v, 0⟩ : BaerGroup b hb) : BaerGroup b hb ⧸ zAxis b hb) = v
  rw [quotientZAxisMulEquiv_mk]
  simp

variable {b hb}

/-- Two elements `g₁, g₂ : BaerGroup b hb` commute if and only if `b g₁.fst g₂.fst = 0`. -/
theorem commute_iff (g₁ g₂ : BaerGroup b hb) : g₁ * g₂ = g₂ * g₁ ↔ b g₁.fst g₂.fst = 0 := by
  rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq]
  refine ⟨fun h ↦ congrArg BaerGroup.snd h, fun h ↦ BaerGroup.ext rfl h⟩

/-- An element `g : BaerGroup b hb` lies in the center if and only if `b g.fst v = 0` for all
`v : V`. -/
theorem mem_center_iff (g : BaerGroup b hb) :
    g ∈ Subgroup.center (BaerGroup b hb) ↔ ∀ v : V, b g.fst v = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h v ↦ ?_, fun h g' ↦ ?_⟩
  · have hv := (commute_iff ⟨v, 0⟩ g).mp (h ⟨v, 0⟩)
    have hneg := LinearMap.IsAlt.neg (B := b) hb v g.fst
    rw [hv, neg_zero] at hneg
    exact hneg.symm
  · exact (commute_iff g' g).mpr (by rw [alt_neg hb g.fst g'.fst, h g'.fst, neg_zero])

/-- When `b` is left-separating, the center of `BaerGroup b hb` coincides with `zAxis b hb`. -/
theorem center_eq_zAxis (hb_sep : b.SeparatingLeft) :
    Subgroup.center (BaerGroup b hb) = zAxis b hb := by
  refine le_antisymm (fun g hg ↦ ?_) (zAxis_le_center b hb)
  rw [mem_zAxis_iff]
  exact hb_sep g.fst ((mem_center_iff g).mp hg)

/-- `BaerGroup b hb` is commutative if and only if `b = 0`. -/
theorem isMulCommutative_iff : IsMulCommutative (BaerGroup b hb) ↔ b = 0 := by
  rw [_root_.isMulCommutative_iff]
  refine ⟨fun h ↦ LinearMap.ext₂ fun u v ↦ (commute_iff ⟨u, 0⟩ ⟨v, 0⟩).mp (h ⟨u, 0⟩ ⟨v, 0⟩),
    fun h g₁ g₂ ↦ (commute_iff g₁ g₂).mpr (by simp [h])⟩

/-- The commutator subgroup of `BaerGroup b hb` is always contained in `zAxis b hb`. -/
theorem commutator_le_zAxis : commutator (BaerGroup b hb) ≤ zAxis b hb := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro g₁ _ g₂ _
  rw [mem_zAxis_iff, commutatorElement_fst]

/-- The commutator subgroup of `BaerGroup b hb` is contained in its center. -/
theorem commutator_le_center : commutator (BaerGroup b hb) ≤ Subgroup.center (BaerGroup b hb) :=
  commutator_le_zAxis.trans (zAxis_le_center b hb)

/-- Every Baer group `Group.BaerGroup b hb` is nilpotent. -/
instance isNilpotent : Group.IsNilpotent (BaerGroup b hb) := by
  have : Group.IsNilpotent (BaerGroup b hb ⧸ zAxis b hb) :=
    (Group.isNilpotent_congr (quotientZAxisMulEquiv b hb)).mpr inferInstance
  exact Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' (zAxis b hb))
    ((QuotientGroup.ker_mk' (zAxis b hb)).symm ▸ zAxis_le_center b hb)

/-- Every Baer group `Group.BaerGroup b hb` has nilpotency class at most $2$. -/
theorem nilpotencyClass_le_two : Group.nilpotencyClass (BaerGroup b hb) ≤ 2 := by
  have hq : Group.nilpotencyClass (BaerGroup b hb ⧸ zAxis b hb) ≤ 1 := by
    have hle := Group.nilpotencyClass_le_of_surjective
      (quotientZAxisMulEquiv b hb).symm.toMonoidHom
      (quotientZAxisMulEquiv b hb).symm.surjective
    exact hle.trans (CommGroup.nilpotencyClass_le_one (G := Multiplicative V))
  have hcls := Group.nilpotencyClass_le_of_ker_le_center (QuotientGroup.mk' (zAxis b hb))
    ((QuotientGroup.ker_mk' (zAxis b hb)).symm ▸ zAxis_le_center b hb)
  exact hcls.trans (Nat.add_le_add_right hq 1)

omit [Invertible (2 : R)] in
private lemma addSubgroup_closure_range_eq_span :
    AddSubgroup.closure (Set.range (Function.uncurry fun u v ↦ b u v)) =
      (Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v))).toAddSubgroup := by
  let S : Set W := Set.range (Function.uncurry fun u v ↦ b u v)
  refine le_antisymm ((AddSubgroup.closure_le _).mpr Submodule.subset_span) ?_
  let M : Submodule R W :=
    { AddSubgroup.closure S with
      smul_mem' := fun r w hw ↦ by
        refine AddSubgroup.closure_induction (p := fun x _ ↦ r • x ∈ AddSubgroup.closure S)
          ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨⟨u, v⟩, rfl⟩
          exact AddSubgroup.subset_closure ⟨(r • u, v), by simp⟩
        · rw [smul_zero]
          exact (AddSubgroup.closure S).zero_mem
        · intro x y _ _ hx hy
          simpa [smul_add] using (AddSubgroup.closure S).add_mem hx hy
        · intro x _ hx
          simpa using (AddSubgroup.closure S).neg_mem hx }
  change Submodule.span R S ≤ M
  exact Submodule.span_le.mpr fun x hx ↦ AddSubgroup.subset_closure hx

/-- Membership in `commutator (BaerGroup b hb)` characterized in terms of `AddSubgroup.closure`
(equivalently `Submodule.span R`) of the image of `b`. -/
theorem mem_commutator_iff (g : BaerGroup b hb) :
    g ∈ commutator (BaerGroup b hb) ↔
      g.fst = 0 ∧ g.snd ∈ Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v)) := by
  refine ⟨fun hg ↦ ⟨commutator_le_zAxis hg, ?_⟩, fun ⟨hfst, hsnd⟩ ↦ ?_⟩
  · have hmem : g ∈ Subgroup.closure (commutatorSet (BaerGroup b hb)) := by
      rwa [_root_.commutator_eq_closure] at hg
    refine Subgroup.closure_induction
      (p := fun x _ ↦ x.snd ∈ Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v)))
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, y, rfl⟩
      rw [commutatorElement_snd]
      exact Submodule.subset_span ⟨(x.fst, y.fst), rfl⟩
    · simp
    · intro x y hx _ hx' hy'
      have hx0 : x.fst = 0 := commutator_le_zAxis (by
        rw [_root_.commutator_eq_closure]
        exact hx)
      simpa [mul_snd, hx0] using Submodule.add_mem _ hx' hy'
    · intro x _ hx'
      simpa [inv_snd] using Submodule.neg_mem _ hx'
  · have hsnd' : g.snd ∈ AddSubgroup.closure (Set.range (Function.uncurry fun u v ↦ b u v)) := by
      rw [addSubgroup_closure_range_eq_span]
      exact hsnd
    have hmem : ∀ w ∈ AddSubgroup.closure (Set.range (Function.uncurry fun u v ↦ b u v)),
        (⟨0, w⟩ : BaerGroup b hb) ∈ commutator (BaerGroup b hb) := by
      intro w hw
      refine AddSubgroup.closure_induction
        (p := fun x _ ↦ (⟨0, x⟩ : BaerGroup b hb) ∈ commutator (BaerGroup b hb))
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨⟨u, v⟩, rfl⟩
        have hcomm : (⟨0, b u v⟩ : BaerGroup b hb) =
            ⁅(⟨u, 0⟩ : BaerGroup b hb), ⟨v, 0⟩⁆ :=
          (commutatorElement_eq (⟨u, 0⟩ : BaerGroup b hb) ⟨v, 0⟩).symm
        change (⟨0, b u v⟩ : BaerGroup b hb) ∈ commutator (BaerGroup b hb)
        rw [hcomm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · exact (commutator (BaerGroup b hb)).one_mem
      · intro x y _ _ hx hy
        have hmul : (⟨0, x + y⟩ : BaerGroup b hb) = ⟨0, x⟩ * ⟨0, y⟩ :=
          BaerGroup.ext (add_zero 0).symm (by simp)
        rw [hmul]
        exact (commutator (BaerGroup b hb)).mul_mem hx hy
      · intro x _ hx
        have hinv : (⟨0, -x⟩ : BaerGroup b hb) = (⟨0, x⟩ : BaerGroup b hb)⁻¹ :=
          BaerGroup.ext (neg_zero).symm rfl
        rw [hinv]
        exact (commutator (BaerGroup b hb)).inv_mem hx
    have hg_eq : g = ⟨0, g.snd⟩ := BaerGroup.ext hfst rfl
    rw [hg_eq]
    exact hmem g.snd hsnd'

/-- The commutator subgroup of `BaerGroup b hb` equals `zAxis b hb` if and only if the image of `b`
spans $W$ as an $R$-module. -/
theorem commutator_eq_zAxis_iff :
    commutator (BaerGroup b hb) = zAxis b hb ↔
      Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v)) = ⊤ := by
  refine ⟨fun h ↦ Submodule.eq_top_iff'.mpr fun w ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (⟨0, w⟩ : BaerGroup b hb) ∈ commutator (BaerGroup b hb) := by
      rw [h, mem_zAxis_iff]
    exact ((mem_commutator_iff ⟨0, w⟩).mp hmem).2
  · ext g
    rw [mem_commutator_iff, mem_zAxis_iff, h]
    simp

/-- When the image of `b` spans $W$, the commutator subgroup of `BaerGroup b hb` equals
`zAxis b hb`. -/
theorem commutator_eq_zAxis
    (hspan : Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v)) = ⊤) :
    commutator (BaerGroup b hb) = zAxis b hb :=
  commutator_eq_zAxis_iff.mpr hspan

/-- When `b` is left-separating and its image spans $W$, the commutator subgroup of `BaerGroup b hb`
equals its center. -/
theorem commutator_eq_center (hb_sep : b.SeparatingLeft)
    (hspan : Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v)) = ⊤) :
    commutator (BaerGroup b hb) = Subgroup.center (BaerGroup b hb) :=
  (commutator_eq_zAxis hspan).trans (center_eq_zAxis hb_sep).symm

/-- `BaerGroup b hb` has nilpotency class $2$ if and only if `b ≠ 0`. -/
theorem nilpotencyClass_eq_two_iff :
    Group.nilpotencyClass (BaerGroup b hb) = 2 ↔ b ≠ 0 := by
  have hle : Group.nilpotencyClass (BaerGroup b hb) ≤ 2 := nilpotencyClass_le_two
  have hiff : Group.nilpotencyClass (BaerGroup b hb) ≤ 1 ↔ b = 0 :=
    Group.IsNilpotent.nilpotencyClass_le_one_iff.trans isMulCommutative_iff
  rw [Ne, ← hiff.not]
  omega

/-- When `b` is left-separating and $V$ is nontrivial, `BaerGroup b hb` has nilpotency class
$2$. -/
theorem nilpotencyClass_eq_two (hb_sep : b.SeparatingLeft) [Nontrivial V] :
    Group.nilpotencyClass (BaerGroup b hb) = 2 :=
  nilpotencyClass_eq_two_iff.mpr hb_sep.ne_zero

/-- When the image of `b` spans $W$ and $W$ is nontrivial, `BaerGroup b hb` has nilpotency class
$2$. -/
theorem nilpotencyClass_eq_two_of_span_eq_top
    (hspan : Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v)) = ⊤)
    [Nontrivial W] : Group.nilpotencyClass (BaerGroup b hb) = 2 := by
  refine nilpotencyClass_eq_two_iff.mpr fun hb0 ↦ ?_
  have hbot : Submodule.span R (Set.range (Function.uncurry fun u v ↦ b u v)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    simp [hb0]
  rw [hbot] at hspan
  exact bot_ne_top hspan

end Structure

section ZModPGroup

/-- Construct `Invertible (2 : ZMod p)` from `Odd p`. -/
@[instance_reducible]
def invertibleTwoOfOdd {p : ℕ} (hp : Odd p) : Invertible (2 : ZMod p) :=
  invertibleOfCoprime (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ hp.not_two_dvd_nat h)

/-- Construct `Invertible (2 : ZMod p)` from `p.Prime` and `p ≠ 2`. -/
@[instance_reducible]
def invertibleTwoOfPrimeNeTwo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Invertible (2 : ZMod p) :=
  invertibleTwoOfOdd (hp.odd_of_ne_two hp2)

variable {p : ℕ} [Invertible (2 : ZMod p)] {V W : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W] (b : V →ₗ[ZMod p] V →ₗ[ZMod p] W)
  (hb : ∀ u : V, b u u = 0)

/-- In `BaerGroup b hb` over `ZMod p`, every element satisfies `g ^ p = 1`. -/
@[simp]
theorem pow_p_eq_one (g : BaerGroup b hb) : g ^ p = 1 := by
  rw [pow_eq]
  refine BaerGroup.ext ?_ ?_ <;> simp [ZModModule.char_nsmul_eq_zero]

/-- Over `ZMod p`, `BaerGroup b hb` is a $p$-group (`IsPGroup p`). -/
theorem isPGroup : IsPGroup p (BaerGroup b hb) := fun g ↦
  ⟨1, by rw [pow_one, pow_p_eq_one]⟩

/-- Over `ZMod p`, the exponent of `BaerGroup b hb` divides `p`. -/
theorem exponent_dvd : Monoid.exponent (BaerGroup b hb) ∣ p :=
  Monoid.exponent_dvd_of_forall_pow_eq_one (pow_p_eq_one b hb)

/-- Over `ZMod p` for prime `p`, every nontrivial `BaerGroup b hb` has exponent `p`. -/
theorem exponent_eq [Fact p.Prime] [Nontrivial (BaerGroup b hb)] :
    Monoid.exponent (BaerGroup b hb) = p := by
  rcases (Nat.dvd_prime Fact.out).mp (exponent_dvd b hb) with h1 | hp
  · exact False.elim (not_subsingleton (BaerGroup b hb) (Monoid.exp_eq_one_iff.mp h1))
  · exact hp

end ZModPGroup

section CentralSquare

section TwoMaps

variable {R V₁ V₂ W : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V₁]
  [Module R V₁] [AddCommGroup V₂] [Module R V₂] [AddCommGroup W] [Module R W]
  {b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W} {b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W}
  (hb₁ : ∀ u : V₁, b₁ u u = 0) (hb₂ : ∀ v : V₂, b₂ v v = 0)

/-- Canonical quotient homomorphism from `BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂` onto
`BaerGroup (b₁.orthogonalSum b₂) _`. -/
def centralProductZAxisHom :
    BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂ →*
      BaerGroup (b₁.orthogonalSum b₂) (LinearMap.orthogonalSum_alt hb₁ hb₂) where
  toFun p := ⟨(p.1.fst, p.2.fst), p.1.snd + p.2.snd⟩
  map_one' := BaerGroup.ext rfl (by simp)
  map_mul' p q := by
    refine BaerGroup.ext rfl ?_
    simp only [Prod.fst_mul, Prod.snd_mul, mul_snd, LinearMap.orthogonalSum_apply, smul_add]
    abel

/-- Evaluation of `Group.BaerGroup.centralProductZAxisHom`. -/
@[simp, grind =]
theorem centralProductZAxisHom_apply (p : BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) :
    centralProductZAxisHom hb₁ hb₂ p = ⟨(p.1.fst, p.2.fst), p.1.snd + p.2.snd⟩ := by
  rw [centralProductZAxisHom]
  rfl

/-- `Group.BaerGroup.centralProductZAxisHom` is surjective. -/
theorem centralProductZAxisHom_surjective :
    Function.Surjective (centralProductZAxisHom hb₁ hb₂) := fun g ↦
  ⟨(⟨g.fst.1, g.snd⟩, ⟨g.fst.2, 0⟩), BaerGroup.ext rfl (by simp)⟩

/-- Anti-diagonal $z$-axis subgroup `Subgroup.closure { p | ∃ w : W, p = (⟨0, w⟩, ⟨0, -w⟩) }`
of `BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂`. -/
def centralProdZAxisDiag : Subgroup (BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) :=
  Subgroup.closure { p | ∃ w : W, p = (⟨0, w⟩, ⟨0, -w⟩) }

/-- Definitional unfolding of `Group.BaerGroup.centralProdZAxisDiag`. -/
theorem centralProdZAxisDiag_def :
    centralProdZAxisDiag hb₁ hb₂ =
      Subgroup.closure { p | ∃ w : W, p = (⟨0, w⟩, ⟨0, -w⟩) } := by
  rw [centralProdZAxisDiag]

/-- `Group.BaerGroup.centralProdZAxisDiag` is contained in the center of
`BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂`. -/
theorem centralProdZAxisDiag_le_center :
    centralProdZAxisDiag hb₁ hb₂ ≤ Subgroup.center (BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨w, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  rintro ⟨g₁, g₂⟩
  have h₁ : (⟨0, w⟩ : BaerGroup b₁ hb₁) ∈ Subgroup.center (BaerGroup b₁ hb₁) :=
    zAxis_le_center b₁ hb₁ ((mem_zAxis_iff).mpr rfl)
  have h₂ : (⟨0, -w⟩ : BaerGroup b₂ hb₂) ∈ Subgroup.center (BaerGroup b₂ hb₂) :=
    zAxis_le_center b₂ hb₂ ((mem_zAxis_iff).mpr rfl)
  exact Prod.ext ((Subgroup.mem_center_iff.mp h₁) g₁) ((Subgroup.mem_center_iff.mp h₂) g₂)

/-- `Group.BaerGroup.centralProdZAxisDiag` is a normal subgroup of
`BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂`. -/
instance instNormalCentralProdZAxisDiag : (centralProdZAxisDiag hb₁ hb₂).Normal :=
  Subgroup.normal_of_le_center (centralProdZAxisDiag_le_center hb₁ hb₂)

/-- Membership characterization for `Group.BaerGroup.centralProdZAxisDiag`. -/
@[simp, grind =]
theorem mem_centralProdZAxisDiag_iff {p : BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂} :
    p ∈ centralProdZAxisDiag hb₁ hb₂ ↔
      p.1.fst = 0 ∧ p.2.fst = 0 ∧ p.1.snd + p.2.snd = 0 := by
  refine ⟨fun hp ↦ ?_, fun ⟨h₁, h₂, hsnd⟩ ↦ ?_⟩
  · refine Subgroup.closure_induction
      (p := fun q _ ↦ q.1.fst = 0 ∧ q.2.fst = 0 ∧ q.1.snd + q.2.snd = 0)
      ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨w, rfl⟩
      exact ⟨rfl, rfl, add_neg_cancel w⟩
    · exact ⟨rfl, rfl, add_zero 0⟩
    · rintro x y _ _ ⟨hx₁, hx₂, hxs⟩ ⟨hy₁, hy₂, hys⟩
      refine ⟨by simp [hx₁, hy₁], by simp [hx₂, hy₂], ?_⟩
      simp only [Prod.fst_mul, Prod.snd_mul, mul_snd, hx₁, hx₂, map_zero, LinearMap.zero_apply,
        smul_zero, add_zero]
      calc x.1.snd + y.1.snd + (x.2.snd + y.2.snd)
          = (x.1.snd + x.2.snd) + (y.1.snd + y.2.snd) := by abel
        _ = 0 := by rw [hxs, hys, add_zero]
    · rintro x _ ⟨hx₁, hx₂, hxs⟩
      refine ⟨by simp [hx₁], by simp [hx₂], ?_⟩
      simp only [Prod.fst_inv, Prod.snd_inv, inv_snd]
      rw [← neg_add, hxs, neg_zero]
  · have hp_eq : p = (⟨0, p.1.snd⟩, ⟨0, -p.1.snd⟩) :=
      Prod.ext (BaerGroup.ext h₁ rfl) (BaerGroup.ext h₂ (eq_neg_of_add_eq_zero_right hsnd))
    rw [hp_eq]
    exact Subgroup.subset_closure ⟨p.1.snd, rfl⟩

/-- The kernel of `centralProductZAxisHom` equals `centralProdZAxisDiag`. -/
@[simp]
theorem ker_centralProductZAxisHom :
    (centralProductZAxisHom hb₁ hb₂).ker = centralProdZAxisDiag hb₁ hb₂ := by
  ext ⟨g₁, g₂⟩
  rw [MonoidHom.mem_ker, centralProductZAxisHom_apply, mem_centralProdZAxisDiag_iff]
  simp [BaerGroup.ext_iff, Prod.ext_iff, and_assoc]

/-- Central product equivalence over the $z$-axes:
`(BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) ⧸ centralProdZAxisDiag hb₁ hb₂ ≃*
  BaerGroup (b₁.orthogonalSum b₂) _`. -/
noncomputable def centralProdZAxisMulEquiv :
    (BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) ⧸ centralProdZAxisDiag hb₁ hb₂ ≃*
      BaerGroup (b₁.orthogonalSum b₂) (LinearMap.orthogonalSum_alt hb₁ hb₂) :=
  QuotientGroup.liftEquiv (centralProdZAxisDiag hb₁ hb₂)
    (centralProductZAxisHom_surjective hb₁ hb₂) (ker_centralProductZAxisHom hb₁ hb₂).symm

/-- Evaluation of `Group.BaerGroup.centralProdZAxisMulEquiv` on a quotient coset. -/
@[simp, grind =]
theorem centralProdZAxisMulEquiv_mk (p : BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) :
    centralProdZAxisMulEquiv hb₁ hb₂
        (p : (BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) ⧸ centralProdZAxisDiag hb₁ hb₂) =
      ⟨(p.1.fst, p.2.fst), p.1.snd + p.2.snd⟩ := by
  rw [centralProdZAxisMulEquiv, QuotientGroup.liftEquiv_coe, centralProductZAxisHom_apply]

/-- Evaluation of `(Group.BaerGroup.centralProdZAxisMulEquiv hb₁ hb₂).symm`. -/
@[simp, grind =]
theorem centralProdZAxisMulEquiv_symm_apply
    (g : BaerGroup (b₁.orthogonalSum b₂) (LinearMap.orthogonalSum_alt hb₁ hb₂)) :
    (centralProdZAxisMulEquiv hb₁ hb₂).symm g =
      ((⟨g.fst.1, g.snd⟩, ⟨g.fst.2, 0⟩) : BaerGroup b₁ hb₁ × BaerGroup b₂ hb₂) := by
  apply (centralProdZAxisMulEquiv hb₁ hb₂).injective
  rw [MulEquiv.apply_symm_apply, centralProdZAxisMulEquiv_mk]
  exact BaerGroup.ext rfl (add_zero _).symm

end TwoMaps

section SelfSquare

variable {R V W : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (b : V →ₗ[R] V →ₗ[R] W) (hb : ∀ u : V, b u u = 0)

/-- The anti-diagonal subgroup generated by `(z, z⁻¹)` for `z ∈ zAxis b hb` is normal. -/
instance instNormalCentralSquareZAxisClosure :
    (Subgroup.closure
      { p : BaerGroup b hb × BaerGroup b hb | ∃ z ∈ zAxis b hb, p = (z, z⁻¹) }).Normal := by
  refine Subgroup.normal_of_le_center ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  rintro ⟨g₁, g₂⟩
  have hzc : z ∈ Subgroup.center (BaerGroup b hb) := zAxis_le_center b hb hz
  have hzc_inv : z⁻¹ ∈ Subgroup.center (BaerGroup b hb) :=
    (Subgroup.center (BaerGroup b hb)).inv_mem hzc
  exact Prod.ext ((Subgroup.mem_center_iff.mp hzc) g₁) ((Subgroup.mem_center_iff.mp hzc_inv) g₂)

/-- The anti-diagonal subgroup generated by `(z, z⁻¹)` for `z ∈ Subgroup.center (BaerGroup b hb)`
is normal. -/
instance instNormalCentralSquareCenterClosure :
    (Subgroup.closure
      { p : BaerGroup b hb × BaerGroup b hb |
        ∃ z ∈ Subgroup.center (BaerGroup b hb), p = (z, z⁻¹) }).Normal := by
  refine Subgroup.normal_of_le_center ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  rintro ⟨g₁, g₂⟩
  have hz_inv : z⁻¹ ∈ Subgroup.center (BaerGroup b hb) :=
    (Subgroup.center (BaerGroup b hb)).inv_mem hz
  exact Prod.ext ((Subgroup.mem_center_iff.mp hz) g₁) ((Subgroup.mem_center_iff.mp hz_inv) g₂)

private lemma closure_zAxis_antidiag_eq_ker :
    Subgroup.closure { p : BaerGroup b hb × BaerGroup b hb | ∃ z ∈ zAxis b hb, p = (z, z⁻¹) } =
      (centralProductZAxisHom hb hb).ker := by
  rw [ker_centralProductZAxisHom, centralProdZAxisDiag_def]
  congr 1
  ext ⟨g₁, g₂⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, h⟩
    have hz0 : z.fst = 0 := (mem_zAxis_iff).mp hz
    refine ⟨z.snd, ?_⟩
    have h₁ : g₁ = ⟨0, z.snd⟩ := (congrArg Prod.fst h).trans (BaerGroup.ext hz0 rfl)
    have h₂ : g₂ = ⟨0, -z.snd⟩ :=
      (congrArg Prod.snd h).trans (BaerGroup.ext (by simp [hz0]) rfl)
    exact Prod.ext h₁ h₂
  · rintro ⟨w, h⟩
    refine ⟨⟨0, w⟩, (mem_zAxis_iff).mpr rfl, ?_⟩
    simpa [inv_def] using h

/-- Central square equivalence over `zAxis b hb`:
`(BaerGroup b hb × BaerGroup b hb) ⧸
  Subgroup.closure { p | ∃ z ∈ zAxis b hb, p = (z, z⁻¹) } ≃* BaerGroup (b.orthogonalSum b) _`. -/
noncomputable def centralSquareZAxisMulEquiv :
    (BaerGroup b hb × BaerGroup b hb) ⧸
        Subgroup.closure
          { p : BaerGroup b hb × BaerGroup b hb | ∃ z ∈ zAxis b hb, p = (z, z⁻¹) } ≃*
      BaerGroup (b.orthogonalSum b) (LinearMap.orthogonalSum_alt hb hb) :=
  QuotientGroup.liftEquiv
    (Subgroup.closure
      { p : BaerGroup b hb × BaerGroup b hb | ∃ z ∈ zAxis b hb, p = (z, z⁻¹) })
    (centralProductZAxisHom_surjective hb hb) (closure_zAxis_antidiag_eq_ker b hb)

/-- Evaluation of `Group.BaerGroup.centralSquareZAxisMulEquiv` on a quotient coset. -/
@[simp, grind =]
theorem centralSquareZAxisMulEquiv_mk (p : BaerGroup b hb × BaerGroup b hb) :
    centralSquareZAxisMulEquiv b hb
        (p : (BaerGroup b hb × BaerGroup b hb) ⧸
          Subgroup.closure
            { q : BaerGroup b hb × BaerGroup b hb | ∃ z ∈ zAxis b hb, q = (z, z⁻¹) }) =
      ⟨(p.1.fst, p.2.fst), p.1.snd + p.2.snd⟩ := by
  rw [centralSquareZAxisMulEquiv, QuotientGroup.liftEquiv_coe, centralProductZAxisHom_apply]

/-- Evaluation of `(Group.BaerGroup.centralSquareZAxisMulEquiv b hb).symm`. -/
@[simp, grind =]
theorem centralSquareZAxisMulEquiv_symm_apply
    (g : BaerGroup (b.orthogonalSum b) (LinearMap.orthogonalSum_alt hb hb)) :
    (centralSquareZAxisMulEquiv b hb).symm g =
      ((⟨g.fst.1, g.snd⟩, ⟨g.fst.2, 0⟩) : BaerGroup b hb × BaerGroup b hb) := by
  apply (centralSquareZAxisMulEquiv b hb).injective
  rw [MulEquiv.apply_symm_apply, centralSquareZAxisMulEquiv_mk]
  exact BaerGroup.ext rfl (add_zero _).symm

private lemma closure_center_antidiag_eq_ker (hb_sep : b.SeparatingLeft) :
    Subgroup.closure
        { p : BaerGroup b hb × BaerGroup b hb |
          ∃ z ∈ Subgroup.center (BaerGroup b hb), p = (z, z⁻¹) } =
      (centralProductZAxisHom hb hb).ker := by
  rw [center_eq_zAxis hb_sep]
  exact closure_zAxis_antidiag_eq_ker b hb

/-- **Central square of a Baer group**: when `b` is left-separating, the central square
`(BaerGroup b hb × BaerGroup b hb) ⧸
  Subgroup.closure { p | ∃ z ∈ Subgroup.center (BaerGroup b hb), p = (z, z⁻¹) }`
is isomorphic to `BaerGroup (b.orthogonalSum b) _`. -/
noncomputable def centralSquareMulEquiv (hb_sep : b.SeparatingLeft) :
    (BaerGroup b hb × BaerGroup b hb) ⧸
        Subgroup.closure
          { p : BaerGroup b hb × BaerGroup b hb |
            ∃ z ∈ Subgroup.center (BaerGroup b hb), p = (z, z⁻¹) } ≃*
      BaerGroup (b.orthogonalSum b) (LinearMap.orthogonalSum_alt hb hb) :=
  QuotientGroup.liftEquiv
    (Subgroup.closure
      { p : BaerGroup b hb × BaerGroup b hb |
        ∃ z ∈ Subgroup.center (BaerGroup b hb), p = (z, z⁻¹) })
    (centralProductZAxisHom_surjective hb hb) (closure_center_antidiag_eq_ker b hb hb_sep)

/-- Evaluation of `Group.BaerGroup.centralSquareMulEquiv` on a quotient coset. -/
@[simp, grind =]
theorem centralSquareMulEquiv_mk (hb_sep : b.SeparatingLeft)
    (p : BaerGroup b hb × BaerGroup b hb) :
    centralSquareMulEquiv b hb hb_sep
        (p : (BaerGroup b hb × BaerGroup b hb) ⧸
          Subgroup.closure
            { q : BaerGroup b hb × BaerGroup b hb |
              ∃ z ∈ Subgroup.center (BaerGroup b hb), q = (z, z⁻¹) }) =
      ⟨(p.1.fst, p.2.fst), p.1.snd + p.2.snd⟩ := by
  rw [centralSquareMulEquiv, QuotientGroup.liftEquiv_coe, centralProductZAxisHom_apply]

/-- Evaluation of `(Group.BaerGroup.centralSquareMulEquiv b hb hb_sep).symm`. -/
@[simp, grind =]
theorem centralSquareMulEquiv_symm_apply (hb_sep : b.SeparatingLeft)
    (g : BaerGroup (b.orthogonalSum b) (LinearMap.orthogonalSum_alt hb hb)) :
    (centralSquareMulEquiv b hb hb_sep).symm g =
      ((⟨g.fst.1, g.snd⟩, ⟨g.fst.2, 0⟩) : BaerGroup b hb × BaerGroup b hb) := by
  apply (centralSquareMulEquiv b hb hb_sep).injective
  rw [MulEquiv.apply_symm_apply, centralSquareMulEquiv_mk]
  exact BaerGroup.ext rfl (add_zero _).symm

end SelfSquare

end CentralSquare

section Intertwining

section GeneralRing

variable {R V₁ W₁ V₂ W₂ : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V₁]
  [Module R V₁] [AddCommGroup W₁] [Module R W₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup W₂] [Module R W₂] {b₁ : V₁ →ₗ[R] V₁ →ₗ[R] W₁} {b₂ : V₂ →ₗ[R] V₂ →ₗ[R] W₂}
  (hb₁ : ∀ u : V₁, b₁ u u = 0) (hb₂ : ∀ v : V₂, b₂ v v = 0)

/-- An intertwining pair of $R$-linear equivalences `(φ, τ)` satisfying
`τ (b₁ u v) = b₂ (φ u) (φ v)` induces a multiplicative group isomorphism
`BaerGroup b₁ hb₁ ≃* BaerGroup b₂ hb₂`. -/
def mulEquivOfLinearEquiv (φ : V₁ ≃ₗ[R] V₂) (τ : W₁ ≃ₗ[R] W₂)
    (hinter : ∀ u v : V₁, τ (b₁ u v) = b₂ (φ u) (φ v)) :
    BaerGroup b₁ hb₁ ≃* BaerGroup b₂ hb₂ where
  toFun g := ⟨φ g.fst, τ g.snd⟩
  invFun g := ⟨φ.symm g.fst, τ.symm g.snd⟩
  left_inv g := BaerGroup.ext (φ.symm_apply_apply g.fst) (τ.symm_apply_apply g.snd)
  right_inv g := BaerGroup.ext (φ.apply_symm_apply g.fst) (τ.apply_symm_apply g.snd)
  map_mul' g₁ g₂ := by
    refine BaerGroup.ext (map_add φ g₁.fst g₂.fst) ?_
    simp [map_add, map_smul, hinter]

/-- Definitional unfolding of `Group.BaerGroup.mulEquivOfLinearEquiv`. -/
theorem mulEquivOfLinearEquiv_def (φ : V₁ ≃ₗ[R] V₂) (τ : W₁ ≃ₗ[R] W₂)
    (hinter : ∀ u v : V₁, τ (b₁ u v) = b₂ (φ u) (φ v)) :
    (mulEquivOfLinearEquiv hb₁ hb₂ φ τ hinter : BaerGroup b₁ hb₁ → BaerGroup b₂ hb₂) =
      fun g ↦ ⟨φ g.fst, τ g.snd⟩ := by
  rw [mulEquivOfLinearEquiv]
  rfl

/-- Evaluation of `Group.BaerGroup.mulEquivOfLinearEquiv`. -/
@[simp, grind =]
theorem mulEquivOfLinearEquiv_apply (φ : V₁ ≃ₗ[R] V₂) (τ : W₁ ≃ₗ[R] W₂)
    (hinter : ∀ u v : V₁, τ (b₁ u v) = b₂ (φ u) (φ v)) (g : BaerGroup b₁ hb₁) :
    mulEquivOfLinearEquiv hb₁ hb₂ φ τ hinter g = ⟨φ g.fst, τ g.snd⟩ := by
  rw [mulEquivOfLinearEquiv]
  rfl

/-- Evaluation of `(Group.BaerGroup.mulEquivOfLinearEquiv ...).symm`. -/
@[simp, grind =]
theorem mulEquivOfLinearEquiv_symm_apply (φ : V₁ ≃ₗ[R] V₂) (τ : W₁ ≃ₗ[R] W₂)
    (hinter : ∀ u v : V₁, τ (b₁ u v) = b₂ (φ u) (φ v)) (g : BaerGroup b₂ hb₂) :
    (mulEquivOfLinearEquiv hb₁ hb₂ φ τ hinter).symm g = ⟨φ.symm g.fst, τ.symm g.snd⟩ := by
  rw [mulEquivOfLinearEquiv]
  rfl

end GeneralRing

section ZModDescent

variable {p : ℕ} [Invertible (2 : ZMod p)] {V₁ W₁ V₂ W₂ : Type*} [AddCommGroup V₁]
  [Module (ZMod p) V₁] [AddCommGroup W₁] [Module (ZMod p) W₁] [AddCommGroup V₂]
  [Module (ZMod p) V₂] [AddCommGroup W₂] [Module (ZMod p) W₂]
  {b₁ : V₁ →ₗ[ZMod p] V₁ →ₗ[ZMod p] W₁} {b₂ : V₂ →ₗ[ZMod p] V₂ →ₗ[ZMod p] W₂}
  {hb₁ : ∀ u : V₁, b₁ u u = 0} {hb₂ : ∀ v : V₂, b₂ v v = 0}

private lemma exists_linearEquiv_intertwining_of_maps_zAxis
    (e : BaerGroup b₁ hb₁ ≃* BaerGroup b₂ hb₂)
    (he_z : ∀ w : W₁, (e ⟨0, w⟩).fst = 0)
    (hesymm_z : ∀ w : W₂, (e.symm ⟨0, w⟩).fst = 0) :
    ∃ (φ : V₁ ≃ₗ[ZMod p] V₂) (τ : W₁ ≃ₗ[ZMod p] W₂),
      ∀ u v : V₁, τ (b₁ u v) = b₂ (φ u) (φ v) := by
  let τ₀ : W₁ ≃+ W₂ :=
    { toFun := fun w ↦ (e ⟨0, w⟩).snd
      invFun := fun w ↦ (e.symm ⟨0, w⟩).snd
      left_inv := fun w ↦ by
        have heq : e ⟨0, w⟩ = ⟨0, (e ⟨0, w⟩).snd⟩ := BaerGroup.ext (he_z w) rfl
        have hback := congrArg BaerGroup.snd (e.symm_apply_apply (⟨0, w⟩ : BaerGroup b₁ hb₁))
        simpa only [← heq] using hback
      right_inv := fun w ↦ by
        have heq : e.symm ⟨0, w⟩ = ⟨0, (e.symm ⟨0, w⟩).snd⟩ := BaerGroup.ext (hesymm_z w) rfl
        have hback := congrArg BaerGroup.snd (e.apply_symm_apply (⟨0, w⟩ : BaerGroup b₂ hb₂))
        simpa only [← heq] using hback
      map_add' := fun w₁ w₂ ↦ by
        have hmul :
            (⟨0, w₁ + w₂⟩ : BaerGroup b₁ hb₁) = (⟨0, w₁⟩ : BaerGroup b₁ hb₁) * ⟨0, w₂⟩ :=
          BaerGroup.ext (add_zero 0).symm (by simp)
        have hm := congrArg BaerGroup.snd
          (hmul ▸ map_mul e (⟨0, w₁⟩ : BaerGroup b₁ hb₁) ⟨0, w₂⟩)
        rw [mul_snd, he_z w₁, map_zero, LinearMap.zero_apply, smul_zero, add_zero] at hm
        exact hm }
  let τ : W₁ ≃ₗ[ZMod p] W₂ :=
    { τ₀ with map_smul' := fun c w ↦ ZMod.map_smul τ₀.toAddMonoidHom c w }
  let φ₀ : V₁ ≃+ V₂ :=
    { toFun := fun u ↦ (e ⟨u, 0⟩).fst
      invFun := fun v ↦ (e.symm ⟨v, 0⟩).fst
      left_inv := fun u ↦ by
        have hsplit : e ⟨u, 0⟩ = ⟨(e ⟨u, 0⟩).fst, 0⟩ * ⟨0, (e ⟨u, 0⟩).snd⟩ :=
          BaerGroup.ext (add_zero _).symm (by simp)
        have hback := congrArg e.symm hsplit
        rw [e.symm_apply_apply, map_mul] at hback
        have hfst := congrArg BaerGroup.fst hback
        simpa [mul_fst, hesymm_z] using hfst.symm
      right_inv := fun v ↦ by
        have hsplit : e.symm ⟨v, 0⟩ = ⟨(e.symm ⟨v, 0⟩).fst, 0⟩ * ⟨0, (e.symm ⟨v, 0⟩).snd⟩ :=
          BaerGroup.ext (add_zero _).symm (by simp)
        have hback := congrArg e hsplit
        rw [e.apply_symm_apply, map_mul] at hback
        have hfst := congrArg BaerGroup.fst hback
        simpa [mul_fst, he_z] using hfst.symm
      map_add' := fun u₁ u₂ ↦ by
        have hsplit :
            (⟨u₁, 0⟩ : BaerGroup b₁ hb₁) * ⟨u₂, 0⟩ =
              ⟨u₁ + u₂, 0⟩ * ⟨0, (⅟(2 : ZMod p)) • b₁ u₁ u₂⟩ :=
          BaerGroup.ext (add_zero _).symm (by simp)
        have hm := congrArg e hsplit
        rw [map_mul, map_mul] at hm
        have hfst := congrArg BaerGroup.fst hm
        simpa [mul_fst, he_z] using hfst.symm }
  let φ : V₁ ≃ₗ[ZMod p] V₂ :=
    { φ₀ with map_smul' := fun c u ↦ ZMod.map_smul φ₀.toAddMonoidHom c u }
  refine ⟨φ, τ, fun u v ↦ ?_⟩
  have hcomm := congrArg e (commutatorElement_eq (⟨u, 0⟩ : BaerGroup b₁ hb₁) ⟨v, 0⟩)
  rw [map_commutatorElement, commutatorElement_eq] at hcomm
  exact (congrArg BaerGroup.snd hcomm).symm

/-- **Isomorphism descent (separating-radical form)**: any group isomorphism between two Baer
groups over `ZMod p` (with `2` invertible) whose alternating bilinear maps are left-separating
descends to an intertwining pair of `(ZMod p)`-linear equivalences `(φ, τ)`. -/
theorem exists_linearEquiv_intertwining
    (hb₁_sep : b₁.SeparatingLeft) (hb₂_sep : b₂.SeparatingLeft)
    (e : BaerGroup b₁ hb₁ ≃* BaerGroup b₂ hb₂) :
    ∃ (φ : V₁ ≃ₗ[ZMod p] V₂) (τ : W₁ ≃ₗ[ZMod p] W₂),
      ∀ u v : V₁, τ (b₁ u v) = b₂ (φ u) (φ v) := by
  refine exists_linearEquiv_intertwining_of_maps_zAxis e (fun w ↦ ?_) (fun w ↦ ?_)
  · have hmem : e ⟨0, w⟩ ∈ Subgroup.center (BaerGroup b₂ hb₂) := by
      have hmap := Subgroup.map_center_eq e
      rw [← hmap]
      refine ⟨⟨0, w⟩, zAxis_le_center b₁ hb₁ ((mem_zAxis_iff).mpr rfl), rfl⟩
    rwa [center_eq_zAxis hb₂_sep, mem_zAxis_iff] at hmem
  · have hmem : e.symm ⟨0, w⟩ ∈ Subgroup.center (BaerGroup b₁ hb₁) := by
      have hmap := Subgroup.map_center_eq e.symm
      rw [← hmap]
      refine ⟨⟨0, w⟩, zAxis_le_center b₂ hb₂ ((mem_zAxis_iff).mpr rfl), rfl⟩
    rwa [center_eq_zAxis hb₁_sep, mem_zAxis_iff] at hmem

/-- **Isomorphism descent (spanning-image form)**: any group isomorphism between two Baer groups
over `ZMod p` (with `2` invertible) whose alternating bilinear maps span their target modules
descends to an intertwining pair of `(ZMod p)`-linear equivalences `(φ, τ)`. -/
theorem exists_linearEquiv_intertwining_of_span_eq_top
    (hb₁_span : Submodule.span (ZMod p) (Set.range (Function.uncurry fun u v ↦ b₁ u v)) = ⊤)
    (hb₂_span : Submodule.span (ZMod p) (Set.range (Function.uncurry fun u v ↦ b₂ u v)) = ⊤)
    (e : BaerGroup b₁ hb₁ ≃* BaerGroup b₂ hb₂) :
    ∃ (φ : V₁ ≃ₗ[ZMod p] V₂) (τ : W₁ ≃ₗ[ZMod p] W₂),
      ∀ u v : V₁, τ (b₁ u v) = b₂ (φ u) (φ v) := by
  refine exists_linearEquiv_intertwining_of_maps_zAxis e (fun w ↦ ?_) (fun w ↦ ?_)
  · have hmem : e ⟨0, w⟩ ∈ commutator (BaerGroup b₂ hb₂) := by
      have hmap : (commutator (BaerGroup b₁ hb₁)).map e.toMonoidHom =
          commutator (BaerGroup b₂ hb₂) := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective _ e.surjective]
      rw [← hmap]
      refine ⟨⟨0, w⟩, ?_, rfl⟩
      rw [commutator_eq_zAxis hb₁_span]
      exact (mem_zAxis_iff).mpr rfl
    rwa [commutator_eq_zAxis hb₂_span, mem_zAxis_iff] at hmem
  · have hmem : e.symm ⟨0, w⟩ ∈ commutator (BaerGroup b₁ hb₁) := by
      have hmap : (commutator (BaerGroup b₂ hb₂)).map e.symm.toMonoidHom =
          commutator (BaerGroup b₁ hb₁) := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective _ e.symm.surjective]
      rw [← hmap]
      refine ⟨⟨0, w⟩, ?_, rfl⟩
      rw [commutator_eq_zAxis hb₂_span]
      exact (mem_zAxis_iff).mpr rfl
    rwa [commutator_eq_zAxis hb₁_span, mem_zAxis_iff] at hmem

end ZModDescent

end Intertwining

section HeisenbergAndWitnesses

/-- The canonical symplectic bilinear form on $R \times R$:
`((x, y), (x', y')) ↦ x * y' - x' * y`. -/
def heisenbergBilin (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v : R × R ↦ u.1 * v.2 - v.1 * u.2)
    (fun u₁ u₂ v ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Evaluation of `Group.BaerGroup.heisenbergBilin`. -/
@[simp, grind =]
theorem heisenbergBilin_apply (R : Type*) [CommRing R] (u v : R × R) :
    heisenbergBilin R u v = u.1 * v.2 - v.1 * u.2 := by
  rw [heisenbergBilin]
  rfl

/-- `Group.BaerGroup.heisenbergBilin R` is alternating. -/
theorem heisenbergBilin_alt (R : Type*) [CommRing R] :
    ∀ u : R × R, heisenbergBilin R u u = 0 := fun u ↦ by
  simp [sub_self]

/-- `Group.BaerGroup.heisenbergBilin R` is left-separating over any commutative ring $R$. -/
theorem heisenbergBilin_separatingLeft (R : Type*) [CommRing R] :
    (heisenbergBilin R).SeparatingLeft := fun u hu ↦ by
  have h1 : u.1 = 0 := by simpa using hu (0, 1)
  have h2 : u.2 = 0 := by
    have := hu (1, 0)
    simpa using this
  exact Prod.ext h1 h2

/-- The image of `Group.BaerGroup.heisenbergBilin R` spans $R$. -/
theorem heisenbergBilin_span_eq_top (R : Type*) [CommRing R] :
    Submodule.span R (Set.range (Function.uncurry fun u v ↦ heisenbergBilin R u v)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro r
  refine Submodule.subset_span ⟨((r, 0), (0, 1)), ?_⟩
  simp

/-- Over any commutative ring $R$ in which $2$ is invertible, `TauCeti.HeisenbergGroup R` is
isomorphic to `BaerGroup (heisenbergBilin R) (heisenbergBilin_alt R)`. -/
def heisenbergMulEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    TauCeti.HeisenbergGroup R ≃*
      BaerGroup (heisenbergBilin R) (heisenbergBilin_alt R) where
  toFun a := ⟨(a.x, a.y), a.z - ⅟(2 : R) * (a.x * a.y)⟩
  invFun g := ⟨g.fst.1, g.fst.2, g.snd + ⅟(2 : R) * (g.fst.1 * g.fst.2)⟩
  left_inv a := by
    ext <;> simp
  right_inv g := by
    refine BaerGroup.ext rfl ?_
    simp
  map_mul' a b := by
    refine BaerGroup.ext rfl ?_
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, mul_snd, heisenbergBilin_apply, smul_eq_mul]
    have h12 : (1 : R) - ⅟(2 : R) = ⅟(2 : R) := by
      have h := invOf_two_add_invOf_two (R := R)
      exact sub_eq_of_eq_add h.symm
    calc
      a.z + b.z + a.x * b.y - ⅟(2 : R) * ((a.x + b.x) * (a.y + b.y))
          = a.z - ⅟(2 : R) * (a.x * a.y) + (b.z - ⅟(2 : R) * (b.x * b.y)) +
              ((1 - ⅟(2 : R)) * (a.x * b.y) - ⅟(2 : R) * (b.x * a.y)) := by ring
      _ = a.z - ⅟(2 : R) * (a.x * a.y) + (b.z - ⅟(2 : R) * (b.x * b.y)) +
            ⅟(2 : R) * (a.x * b.y - b.x * a.y) := by rw [h12]; ring

/-- Positive non-abelian `[Nontrivial]` witness over $\mathbb{Z}/3\mathbb{Z}$:
`BaerGroup (heisenbergBilin (ZMod 3)) _` is nontrivial of cardinality $27$, two-step nilpotent of
class $2$, a $3$-group of exponent $3$, and has coinciding center, commutator subgroup, and
$z$-axis. -/
theorem exists_nontrivial_baerGroup_zmod_three :
    let h2 : Invertible (2 : ZMod 3) := invertibleTwoOfPrimeNeTwo (Nat.prime_three) (by decide)
    let G := @BaerGroup (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3) _ h2 _ _ _ _
      (heisenbergBilin (ZMod 3)) (heisenbergBilin_alt (ZMod 3))
    Nontrivial G ∧ Nat.card G = 27 ∧ (Group.IsNilpotent G ∧ commutator G ≤ Subgroup.center G) ∧
      Group.nilpotencyClass G = 2 ∧ IsPGroup 3 G ∧ Monoid.exponent G = 3 ∧
      Subgroup.center G = @zAxis (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3) _ h2 _ _ _ _
        (heisenbergBilin (ZMod 3)) (heisenbergBilin_alt (ZMod 3)) ∧
      commutator G = @zAxis (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3) _ h2 _ _ _ _
        (heisenbergBilin (ZMod 3)) (heisenbergBilin_alt (ZMod 3)) := by
  let _ : Invertible (2 : ZMod 3) := invertibleTwoOfPrimeNeTwo (Nat.prime_three) (by decide)
  have hcard : Nat.card (BaerGroup (heisenbergBilin (ZMod 3)) (heisenbergBilin_alt (ZMod 3))) =
      27 := by
    rw [natCard_eq, Nat.card_prod, Nat.card_zmod]
  exact ⟨inferInstance, hcard, ⟨inferInstance, commutator_le_center⟩,
    nilpotencyClass_eq_two (heisenbergBilin_separatingLeft (ZMod 3)),
    isPGroup _ _, exponent_eq _ _,
    center_eq_zAxis (heisenbergBilin_separatingLeft (ZMod 3)),
    commutator_eq_zAxis (heisenbergBilin_span_eq_top (ZMod 3))⟩

/-- Negative sharpness witness: for the zero alternating bilinear map on $\mathbb{Z}/3\mathbb{Z}$,
the Baer group is commutative of nilpotency class $1 \neq 2$ and its center is `⊤`, strictly
containing `zAxis`. -/
theorem not_nilpotencyClass_eq_two_zero_witness :
    let h2 : Invertible (2 : ZMod 3) := invertibleTwoOfPrimeNeTwo (Nat.prime_three) (by decide)
    let b0 : ZMod 3 →ₗ[ZMod 3] ZMod 3 →ₗ[ZMod 3] ZMod 3 := 0
    have hb0 : ∀ u : ZMod 3, b0 u u = 0 := fun _ ↦ rfl
    let G := @BaerGroup (ZMod 3) (ZMod 3) (ZMod 3) _ h2 _ _ _ _ b0 hb0
    IsMulCommutative G ∧ Group.nilpotencyClass G ≠ 2 ∧
      Subgroup.center G ≠ @zAxis (ZMod 3) (ZMod 3) (ZMod 3) _ h2 _ _ _ _ b0 hb0 := by
  let _ : Invertible (2 : ZMod 3) := invertibleTwoOfPrimeNeTwo (Nat.prime_three) (by decide)
  let b0 : ZMod 3 →ₗ[ZMod 3] ZMod 3 →ₗ[ZMod 3] ZMod 3 := 0
  have hb0 : ∀ u : ZMod 3, b0 u u = 0 := fun _ ↦ rfl
  have hcomm : IsMulCommutative (BaerGroup b0 hb0) := isMulCommutative_iff.mpr rfl
  refine ⟨hcomm, nilpotencyClass_eq_two_iff.not.mpr (not_not.mpr rfl), ?_⟩
  intro heq
  have hmem : (⟨1, 0⟩ : BaerGroup b0 hb0) ∈ zAxis b0 hb0 := by
    rw [← heq, @Subgroup.center_eq_top (BaerGroup b0 hb0) _ hcomm]
    trivial
  exact one_ne_zero (mem_zAxis_iff.mp hmem)

/-- Negative sharpness witness for the spanning hypothesis: embedding `heisenbergBilin (ZMod 3)`
into `ZMod 3 × ZMod 3` yields a left-separating alternating map whose center equals `zAxis` while
its commutator subgroup is strictly smaller than `zAxis`. -/
theorem separatingLeft_not_commutator_eq_zAxis_witness :
    let h2 : Invertible (2 : ZMod 3) := invertibleTwoOfPrimeNeTwo (Nat.prime_three) (by decide)
    let b : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] (ZMod 3 × ZMod 3) →ₗ[ZMod 3] (ZMod 3 × ZMod 3) :=
      LinearMap.llcomp (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3)
        (LinearMap.inl (ZMod 3) (ZMod 3) (ZMod 3)) ∘ₗ heisenbergBilin (ZMod 3)
    have hb : ∀ u : ZMod 3 × ZMod 3, b u u = 0 := fun u ↦ by
      rw [LinearMap.comp_apply, LinearMap.llcomp_apply, heisenbergBilin_alt, map_zero]
    let G := @BaerGroup (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) _ h2 _ _ _ _ b hb
    b.SeparatingLeft ∧
      Subgroup.center G =
        @zAxis (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) _ h2 _ _ _ _ b hb ∧
      commutator G ≠
        @zAxis (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) _ h2 _ _ _ _ b hb := by
  let _ : Invertible (2 : ZMod 3) := invertibleTwoOfPrimeNeTwo (Nat.prime_three) (by decide)
  let b : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] (ZMod 3 × ZMod 3) →ₗ[ZMod 3] (ZMod 3 × ZMod 3) :=
    LinearMap.llcomp (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3)
      (LinearMap.inl (ZMod 3) (ZMod 3) (ZMod 3)) ∘ₗ heisenbergBilin (ZMod 3)
  have hb : ∀ u : ZMod 3 × ZMod 3, b u u = 0 := fun u ↦ by
    rw [LinearMap.comp_apply, LinearMap.llcomp_apply, heisenbergBilin_alt, map_zero]
  have hsep : b.SeparatingLeft := fun u hu ↦
    heisenbergBilin_separatingLeft (ZMod 3) u fun v ↦
      congrArg Prod.fst (hu v)
  refine ⟨hsep, center_eq_zAxis hsep, ?_⟩
  intro hcomm
  have hmem : (⟨0, (0, 1)⟩ : BaerGroup b hb) ∈ commutator (BaerGroup b hb) := by
    rw [hcomm, mem_zAxis_iff]
  obtain ⟨_, hsnd⟩ := (mem_commutator_iff _).mp hmem
  have hle : Submodule.span (ZMod 3) (Set.range (Function.uncurry fun u v ↦ b u v)) ≤
      LinearMap.range (LinearMap.inl (ZMod 3) (ZMod 3) (ZMod 3)) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨heisenbergBilin (ZMod 3) u v, rfl⟩
  obtain ⟨x, hx⟩ := hle hsnd
  have hsnd_eq := congrArg Prod.snd hx
  exact one_ne_zero hsnd_eq.symm

end HeisenbergAndWitnesses

end BaerGroup

end Group

end
