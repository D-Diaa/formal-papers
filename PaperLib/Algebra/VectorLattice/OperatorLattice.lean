module

public import PaperLib.Algebra.VectorLattice.KantorovichLattice
public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Operator Lattices, Ogasawara's Band Theorem, and Unital Operator Algebras

For lattice-ordered vector spaces `X` and `Y`, this module connects the Riesz–Kantorovich Dedekind
complete lattice `OrderBoundedLinearMap ℝ X Y` ($\mathcal{L}_b(X, Y)$) with order convergence,
bands, unital operator algebras, and finite-rank coordinate decompositions:

1. **Order-boundedness bridge and Archimedean permanence**:
   `OrderBoundedLinearMap.isOrderBounded_coe` (`VectorLattice.IsOrderBounded (T : X → Y)`) and
   Archimedean inheritance `OrderBoundedLinearMap.instIsArchimedeanLatticeGroup`.
2. **Downward-directed infima, pointwise order convergence, and double limits**: positive-cone
   infima (`isGLB_csInf_apply_directed`, `isGLB_zero_iff_forall_nonneg`,
   `tendstoDown_zero_iff_forall_nonneg`), pointwise order convergence from operator order
   convergence (`orderTendsto_abs_apply_of_orderTendsto`, `orderTendsto_apply_of_orderTendsto`),
   and the Dedekind-complete double-bound lemma `VectorLattice.orderTendsto_zero_of_double_bound`.
3. **Ogasawara's band theorem**: `OrderBoundedLinearMap.orderContinuousSubmodule X Y`
   ($\mathcal{L}_n(X, Y)$) is a band (hence a projection band) of `OrderBoundedLinearMap ℝ X Y`
   whenever `Y` is Dedekind complete (`isBand_orderContinuousSubmodule`).
4. **Unital Dedekind complete operator algebra $\mathcal{L}_b(X)$**: `Ring`, `Algebra ℝ`,
   `ZeroLEOneClass`, `mul_nonneg`, modulus submultiplicativity `abs_mul_le`, the lattice-closed
   subalgebra `orderContinuousSubalgebra X`, unconditional right order-continuity of multiplication,
   and left order-continuity of multiplication by `T ∈ orderContinuousSubmodule X X`.
5. **Finite-rank coordinate decomposition and 2D witnesses**: expansion of finite-rank
   order-continuous linear maps via order-continuous linear functionals
   (`exists_fin_decomp_of_isOrderContinuous_range_finite`, `exists_fin_decomp_of_range_finite`),
   with non-commutative, nilpotent, and signed-diagonal witnesses on `ℝ × ℝ` and `Fin 2 → ℝ`.

## Main declarations

- `OrderBoundedLinearMap.isOrderBounded_coe`,
  `OrderBoundedLinearMap.instIsArchimedeanLatticeGroup`
- `OrderBoundedLinearMap.isGLB_csInf_apply_directed`,
  `OrderBoundedLinearMap.csInf_apply_of_directed`,
  `OrderBoundedLinearMap.isGLB_zero_iff_forall_nonneg`,
  `OrderBoundedLinearMap.tendstoDown_zero_iff_forall_nonneg`,
  `OrderBoundedLinearMap.orderTendsto_abs_apply_of_orderTendsto`,
  `OrderBoundedLinearMap.orderTendsto_apply_of_orderTendsto`,
  `VectorLattice.orderTendsto_zero_of_double_bound`
- `OrderBoundedLinearMap.orderContinuousSubmodule`,
  `OrderBoundedLinearMap.isOrderContinuous_iff_isGLB_image_zero`,
  `OrderBoundedLinearMap.isBand_orderContinuousSubmodule`,
  `OrderBoundedLinearMap.isProjectionBand_orderContinuousSubmodule`
- `OrderBoundedLinearMap.instRing`, `OrderBoundedLinearMap.instAlgebra`,
  `OrderBoundedLinearMap.instZeroLEOneClass`, `OrderBoundedLinearMap.mul_nonneg`,
  `OrderBoundedLinearMap.abs_comp_le`, `OrderBoundedLinearMap.abs_mul_le`,
  `OrderBoundedLinearMap.orderContinuousSubalgebra`,
  `OrderBoundedLinearMap.orderTendsto_mul_right_zero`,
  `OrderBoundedLinearMap.orderTendsto_mul_right`,
  `OrderBoundedLinearMap.orderTendsto_mul_left_zero`,
  `OrderBoundedLinearMap.orderTendsto_mul_left`
- `VectorLattice.exists_fin_decomp_of_isOrderContinuous_range_finite`,
  `OrderBoundedLinearMap.exists_fin_decomp_of_range_finite`,
  `OrderBoundedLinearMap.signedDiagRealProd`, `OrderBoundedLinearMap.signedDiagFinTwoReal`,
  `OrderBoundedLinearMap.upperNilpotentRealProd`, `OrderBoundedLinearMap.exists_mul_ne_real_prod`
-/

@[expose] public section

open scoped Pointwise
open PaperLib

/-! ### Section 1: Order-Bounded Linear Map Bridges and Archimedean Permanence -/

private theorem linearMap_isOrderBounded_iff_vectorLattice {R X Y : Type*} [Semiring R]
    [AddCommMonoid X] [Preorder X] [Module R X] [AddCommMonoid Y] [Lattice Y] [Module R Y]
    {T : X →ₗ[R] Y} :
    PaperLib.LinearMap.IsOrderBounded T ↔ VectorLattice.IsOrderBounded (T : X → Y) := by
  rw [PaperLib.LinearMap.isOrderBounded_iff]
  refine ⟨fun hT S hS ↦ ?_, fun hT a b _ ↦
    VectorLattice.isOrderBoundedSet_iff_bddBelow_and_bddAbove.mp
      (hT (VectorLattice.isOrderBoundedSet_Icc a b))⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Set.image_empty]; exact VectorLattice.isOrderBoundedSet_empty
  · obtain ⟨a, b, hab⟩ := hS
    exact (VectorLattice.isOrderBoundedSet_iff_bddBelow_and_bddAbove.mpr
      (hT ((hab hx₀).1.trans (hab hx₀).2))).subset (Set.image_mono hab)

namespace OrderBoundedLinearMap
open PaperLib.OrderBoundedLinearMap
section BridgeAndArchimedean
/-- The underlying map of `T : OrderBoundedLinearMap R X Y` into a lattice-ordered codomain
satisfies `VectorLattice.IsOrderBounded`. -/
theorem isOrderBounded_coe {R X Y : Type*} [Semiring R]
    [AddCommMonoid X] [Preorder X] [Module R X] [AddCommMonoid Y] [Lattice Y] [Module R Y]
    (T : OrderBoundedLinearMap R X Y) : VectorLattice.IsOrderBounded (T : X → Y) :=
  linearMap_isOrderBounded_iff_vectorLattice.mp T.isOrderBounded

/-- Pointwise inheritance of `IsArchimedeanLatticeGroup` on `OrderBoundedLinearMap R X Y`. -/
instance instIsArchimedeanLatticeGroup {R X Y : Type*} [Semiring R]
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module R X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module R Y]
    [IsArchimedeanLatticeGroup Y] :
    IsArchimedeanLatticeGroup (OrderBoundedLinearMap R X Y) where
  eq_zero_of_forall_nsmul_le S T hS hT hb := by
    have h0 : ∀ ⦃x : X⦄, 0 ≤ x → S x = 0 := fun _ hx ↦
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hS hx) (hT hx) fun n ↦ hb n hx
    ext x; rw [← posPart_sub_negPart x, map_sub, h0 (posPart_nonneg x),
      h0 (negPart_nonneg x), sub_zero, zero_apply]
end BridgeAndArchimedean
end OrderBoundedLinearMap

/-! ### Section 2: Downward-Directed Infima, Pointwise Order Convergence, and Double Limits -/

namespace OrderBoundedLinearMap
open PaperLib.OrderBoundedLinearMap
section DirectedInfAndConvergence
variable {K X Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module K X] [PosSMulMono K X]
  [AddCommGroup Y] [ConditionallyCompleteLattice Y] [IsOrderedAddMonoid Y]
  [Module K Y] [PosSMulMono K Y]

/-- **Downward-directed infimum evaluation (`IsGLB` form)**: `(sInf 𝒮) x` is the greatest lower
bound of `{T x | T ∈ 𝒮}` for `0 ≤ x` when `𝒮` is nonempty, bounded below, and directed downward. -/
theorem isGLB_csInf_apply_directed {𝒮 : Set (OrderBoundedLinearMap K X Y)}
    (hne : 𝒮.Nonempty) (hbdd : BddBelow 𝒮) (hdir : DirectedOn (· ≥ ·) 𝒮) {x : X} (hx : 0 ≤ x) :
    IsGLB ((fun T : OrderBoundedLinearMap K X Y ↦ T x) '' 𝒮) ((sInf 𝒮) x) := by
  have ⟨L, hL⟩ := hbdd
  have hbdd_neg : BddAbove (-𝒮) := ⟨-L, fun T hT ↦ by
    rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hL hT)⟩
  have hdir_neg : DirectedOn (· ≤ ·) (-𝒮) := fun A hA B hB ↦ by
    rw [Set.mem_neg] at hA hB; obtain ⟨C, hC, hCA, hCB⟩ := hdir (-A) hA (-B) hB
    exact ⟨-C, Set.neg_mem_neg.mpr hC, le_neg.mpr hCA, le_neg.mpr hCB⟩
  have hneg_set : (-𝒮) = (- ·) '' 𝒮 := by
    ext T; simp only [Set.mem_neg, Set.mem_image]
    exact ⟨fun h ↦ ⟨-T, h, neg_neg T⟩, by rintro ⟨S, hS, rfl⟩; simpa using hS⟩
  have hsSup_eq : sSup (-𝒮) = -sInf 𝒮 := (isLUB_csSup hne.neg hbdd_neg).unique
    (hneg_set ▸ VectorLattice.isLUB_neg_iff_isGLB.mpr (isGLB_csInf hne hbdd))
  have hlub := isLUB_csSup_apply_directed hne.neg hbdd_neg hdir_neg hx
  have himg : ((fun T : OrderBoundedLinearMap K X Y ↦ T x) '' (-𝒮)) =
      (- ·) '' ((fun T : OrderBoundedLinearMap K X Y ↦ T x) '' 𝒮) := by
    rw [hneg_set, Set.image_image, Set.image_image]; rfl
  rw [himg, hsSup_eq, neg_apply] at hlub
  exact VectorLattice.isLUB_neg_iff_isGLB.mp hlub

/-- **Downward-directed infimum evaluation (`sInf` form)**: `(sInf 𝒮) x = sInf ((· x) '' 𝒮)` for
`0 ≤ x` when `𝒮` is nonempty, bounded below, and directed downward. -/
theorem csInf_apply_of_directed {𝒮 : Set (OrderBoundedLinearMap K X Y)}
    (hne : 𝒮.Nonempty) (hbdd : BddBelow 𝒮) (hdir : DirectedOn (· ≥ ·) 𝒮) {x : X} (hx : 0 ≤ x) :
    (sInf 𝒮) x = sInf ((fun T : OrderBoundedLinearMap K X Y ↦ T x) '' 𝒮) :=
  ((isGLB_csInf_apply_directed hne hbdd hdir hx).csInf_eq (hne.image _)).symm

/-- Pointwise characterization of `IsGLB 𝒮 0` for a nonempty downward-directed subset `𝒮` of
`OrderBoundedLinearMap K X Y`. -/
theorem isGLB_zero_iff_forall_nonneg {𝒮 : Set (OrderBoundedLinearMap K X Y)}
    (hne : 𝒮.Nonempty) (hdir : DirectedOn (· ≥ ·) 𝒮) :
    IsGLB 𝒮 0 ↔
      ∀ x : X, 0 ≤ x → IsGLB ((fun T : OrderBoundedLinearMap K X Y ↦ T x) '' 𝒮) 0 := by
  refine ⟨fun h0 x hx ↦ ?_, fun h ↦ ⟨fun S hS x hx ↦ (h x hx).1 ⟨S, hS, rfl⟩,
    fun B hB x hx ↦ (h x hx).2 (by rintro _ ⟨S, hS, rfl⟩; exact hB hS hx)⟩⟩
  have hbdd : BddBelow 𝒮 := ⟨0, h0.1⟩
  simpa [(isGLB_csInf hne hbdd).unique h0] using isGLB_csInf_apply_directed hne hbdd hdir hx

/-- Pointwise characterization of downward infimum convergence `S_α ↓ 0` in
`OrderBoundedLinearMap K X Y` on a nonempty directed index set. -/
theorem tendstoDown_zero_iff_forall_nonneg {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] {S : Γ → OrderBoundedLinearMap K X Y} :
    VectorLattice.TendstoDown S 0 ↔
      ∀ x : X, 0 ≤ x → VectorLattice.TendstoDown (fun α ↦ S α x) 0 := by
  have hdir_of_anti (ha : Antitone S) : DirectedOn (· ≥ ·) (Set.range S) := by
    rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩; obtain ⟨α₃, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    exact ⟨S α₃, ⟨α₃, rfl⟩, ha h₁, ha h₂⟩
  have himg (x : X) : ((fun T : OrderBoundedLinearMap K X Y ↦ T x) '' Set.range S) =
      Set.range (fun α ↦ S α x) := by ext y; simp
  refine ⟨fun h x hx ↦ ⟨fun α β hαβ ↦ h.antitone hαβ hx,
    himg x ▸ (isGLB_zero_iff_forall_nonneg (Set.range_nonempty S)
      (hdir_of_anti h.antitone)).mp h.isGLB x hx⟩, fun h ↦ ?_⟩
  have hanti : Antitone S := fun α β hαβ x hx ↦ (h x hx).antitone hαβ
  exact ⟨hanti, (isGLB_zero_iff_forall_nonneg (Set.range_nonempty S) (hdir_of_anti hanti)).mpr
    fun x hx ↦ (himg x).symm ▸ (h x hx).isGLB⟩

/-- If `R_γ →^o T` in `OrderBoundedLinearMap K X Y`, then `|R_γ - T| w →^o 0` in `Y` for every
`w ≥ 0` in `X`. -/
theorem orderTendsto_abs_apply_of_orderTendsto {Γ : Type*} [Preorder Γ]
    {R : Γ → OrderBoundedLinearMap K X Y} {T : OrderBoundedLinearMap K X Y}
    (hRT : VectorLattice.OrderTendsto R T) {w : X} (hw : 0 ≤ w) :
    VectorLattice.OrderTendsto (fun γ ↦ |R γ - T| w) 0 := by
  obtain ⟨𝒮, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hRT
  refine VectorLattice.orderTendsto_iff.mpr
    ⟨(fun S : OrderBoundedLinearMap K X Y ↦ S w) '' 𝒮, hne.image _, ?_,
      (isGLB_zero_iff_forall_nonneg hne hdir).mp hglb w hw, ?_⟩
  · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩; obtain ⟨S₃, hS₃, h₁, h₂⟩ := hdir S₁ hS₁ S₂ hS₂
    exact ⟨S₃ w, ⟨S₃, hS₃, rfl⟩, h₁ hw, h₂ hw⟩
  · rintro _ ⟨S, hS, rfl⟩; obtain ⟨γ₀, hγ₀⟩ := hbound S hS
    exact ⟨γ₀, fun γ hγ ↦ by
      rw [sub_zero, abs_of_nonneg (abs_nonneg (R γ - T) hw)]; exact hγ₀ γ hγ hw⟩

/-- If `R_γ →^o T` in `OrderBoundedLinearMap K X Y`, then `R_γ x →^o T x` in `Y` for every
`x : X`. -/
theorem orderTendsto_apply_of_orderTendsto {Γ : Type*} [Preorder Γ]
    {R : Γ → OrderBoundedLinearMap K X Y} {T : OrderBoundedLinearMap K X Y}
    (hRT : VectorLattice.OrderTendsto R T) (x : X) :
    VectorLattice.OrderTendsto (fun γ ↦ R γ x) (T x) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ :=
    VectorLattice.orderTendsto_iff.mp (orderTendsto_abs_apply_of_orderTendsto hRT (abs_nonneg x))
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := hbound s hs
  refine ⟨γ₀, fun γ hγ ↦ (show |R γ x - T x| ≤ |R γ - T| |x| by
    rw [← sub_apply]; exact abs_apply_le_abs_abs (R γ - T) x).trans
      ((le_abs_self _).trans (by simpa only [sub_zero] using hγ₀ γ hγ))⟩

end DirectedInfAndConvergence
end OrderBoundedLinearMap

namespace VectorLattice
open PaperLib.VectorLattice
section DoubleLimit

private lemma orderTendsto_sub_zero_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} : OrderTendsto x a ↔ OrderTendsto (fun α ↦ x α - a) 0 := by
  simp only [orderTendsto_iff, sub_zero]

private theorem OrderTendsto.le_of_forall_le {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a c : E}
    (hx : OrderTendsto x a) (hle : ∀ α : Γ, x α ≤ c) : a ≤ c := by
  have hEq : (fun α : Γ ↦ x α ⊔ c) = fun _ ↦ c := funext fun α ↦ sup_eq_right.mpr (hle α)
  exact le_sup_left.trans_eq ((hx.sup (orderTendsto_const c)).unique (hEq ▸ orderTendsto_const c))

private theorem OrderTendsto.ge_of_forall_ge {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a c : E}
    (hx : OrderTendsto x a) (hge : ∀ α : Γ, c ≤ x α) : c ≤ a := by
  have hEq : (fun α : Γ ↦ x α ⊓ c) = fun _ ↦ c := funext fun α ↦ inf_eq_right.mpr (hge α)
  exact ((hx.inf (orderTendsto_const c)).unique (hEq ▸ orderTendsto_const c)).symm.trans_le
    inf_le_left

/-- **Double-bound order convergence criterion**: in a Dedekind complete lattice-ordered abelian
group `Y`, if `0 ≤ z k` and `z k ≤ d m + e m k` for all `m, k : ℕ` with `d →^o 0` and
`e m →^o 0` for each `m : ℕ`, then `z →^o 0`. -/
theorem orderTendsto_zero_of_double_bound {Y : Type*} [AddCommGroup Y]
    [ConditionallyCompleteLattice Y] [IsOrderedAddMonoid Y]
    {z d : ℕ → Y} {e : ℕ → ℕ → Y} (hz0 : ∀ k, 0 ≤ z k)
    (hle : ∀ m k, z k ≤ d m + e m k) (hd : OrderTendsto d 0)
    (he : ∀ m, OrderTendsto (e m) 0) :
    OrderTendsto z 0 := by
  obtain ⟨k₁, u, hu0, hk₁⟩ := (he 0).eventually_bdd
  let B : Y := |d 0| + u
  have hB0 : 0 ≤ B := add_nonneg (abs_nonneg (d 0)) hu0
  have hzB : ∀ k ≥ k₁, z k ≤ B := fun k hk ↦
    (hle 0 k).trans (add_le_add (le_abs_self (d 0)) ((le_abs_self (e 0 k)).trans (hk₁ k hk)))
  have hbdd : ∀ n ≥ k₁, BddAbove (z '' Set.Ici n) := fun n hn ↦
    ⟨B, by rintro _ ⟨k, hk, rfl⟩; exact hzB k (hn.trans hk)⟩
  have hne : ∀ n : ℕ, (z '' Set.Ici n).Nonempty := fun n ↦ ⟨z n, n, Set.mem_Ici.mpr le_rfl, rfl⟩
  let w : ℕ → Y := fun n ↦ if k₁ ≤ n then sSup (z '' Set.Ici n) else B
  refine StrongOrderTendsto.orderTendsto ⟨w, ⟨?_, ?_, ?_⟩, k₁, fun n hn ↦ ?_⟩
  · intro n₁ n₂ hn
    by_cases h₁ : k₁ ≤ n₁
    · have h₂ : k₁ ≤ n₂ := h₁.trans hn
      simpa only [w, h₁, h₂, ite_true] using
        csSup_le_csSup (hbdd n₁ h₁) (hne n₂) (Set.image_mono (Set.Ici_subset_Ici.mpr hn))
    · by_cases h₂ : k₁ ≤ n₂
      · simp only [w, h₁, h₂, ite_false, ite_true]
        refine csSup_le (hne n₂) ?_; rintro _ ⟨k, hk, rfl⟩; exact hzB k (h₂.trans hk)
      · simp only [w, h₁, h₂, ite_false, le_rfl]
  · rintro _ ⟨n, rfl⟩
    by_cases hn : k₁ ≤ n
    · simp only [w, hn, ite_true]
      exact (hz0 n).trans (le_csSup (hbdd n hn) ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
    · simpa only [w, hn, ite_false] using hB0
  · intro b hb
    obtain ⟨Sd, _, _, hglbd, hboundd⟩ := orderTendsto_iff.mp hd
    refine hglbd.2 fun s hs ↦ ?_
    obtain ⟨m, hm⟩ := hboundd s hs
    have hdm : d m ≤ s := (le_abs_self (d m)).trans (by simpa only [sub_zero] using hm m le_rfl)
    obtain ⟨Se, _, _, hglbe, hbounde⟩ := orderTendsto_iff.mp (he m)
    refine sub_nonpos.mp (hglbe.2 fun t ht ↦ sub_le_iff_le_add'.mpr ?_)
    obtain ⟨k₂, hk₂⟩ := hbounde t ht
    let n : ℕ := max k₁ k₂
    have hn₁ : k₁ ≤ n := le_max_left k₁ k₂
    have hwn : w n ≤ s + t := by
      simp only [w, hn₁, ite_true]; refine csSup_le (hne n) ?_; rintro _ ⟨k, hk, rfl⟩
      have hek : e m k ≤ t := (le_abs_self (e m k)).trans
        (by simpa only [sub_zero] using hk₂ k ((le_max_right k₁ k₂).trans hk))
      exact (hle m k).trans (add_le_add hdm hek)
    exact (hb ⟨n, rfl⟩).trans hwn
  · simp only [w, hn, ite_true, sub_zero, abs_of_nonneg (hz0 n)]
    exact le_csSup (hbdd n hn) ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩

end DoubleLimit
end VectorLattice

/-! ### Section 3: Ogasawara's Band Theorem for Order-Continuous Operators -/

namespace OrderBoundedLinearMap
open PaperLib.OrderBoundedLinearMap
section OrderContinuousSubmoduleDefs
variable (X Y : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X]
  [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]

/-- Real submodule $\mathcal{L}_n(X, Y)$ of `OrderBoundedLinearMap ℝ X Y` consisting of
order-continuous linear operators. -/
def orderContinuousSubmodule : Submodule ℝ (OrderBoundedLinearMap ℝ X Y) where
  carrier := {T : OrderBoundedLinearMap ℝ X Y | VectorLattice.IsOrderContinuous (T : X → Y)}
  zero_mem' _ _ _ _ _ _ _ := VectorLattice.orderTendsto_const 0
  add_mem' hS hT _ _ _ _ x a hx := (hS x a hx).add (hT x a hx)
  smul_mem' r _ hT _ _ _ _ x a hx := (hT x a hx).smul r

lemma orderContinuousSubmodule_def :
    (orderContinuousSubmodule X Y : Set (OrderBoundedLinearMap ℝ X Y)) =
      {T : OrderBoundedLinearMap ℝ X Y | VectorLattice.IsOrderContinuous (T : X → Y)} := rfl

variable {X Y} in
/-- Membership in `OrderBoundedLinearMap.orderContinuousSubmodule X Y` unfolds to
`VectorLattice.IsOrderContinuous (T : X → Y)`. -/
@[simp, grind =] lemma mem_orderContinuousSubmodule_iff {T : OrderBoundedLinearMap ℝ X Y} :
    T ∈ orderContinuousSubmodule X Y ↔ VectorLattice.IsOrderContinuous (T : X → Y) := Iff.rfl
end OrderContinuousSubmoduleDefs

private lemma sub_posPart_sub_eq_inf {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {u s : X} : u - (u - s)⁺ = u ⊓ s := by
  refine le_antisymm (le_inf (sub_le_self u (posPart_nonneg _)) ?_) ?_
  · exact sub_le_iff_le_add.mpr (le_sup_left.trans_eq (sup_eq_add_posPart_sub u s))
  · exact le_sub_comm.mp (sup_le (sub_le_sub_left inf_le_right u) (sub_nonneg.mpr inf_le_left))

private lemma isGLB_restricted_zero {X : Type*} [Preorder X] [Zero X] {S : Set X} {s₀ : X}
    (hs₀ : s₀ ∈ S) (hdir : DirectedOn (· ≥ ·) S) (hglb : IsGLB S 0) :
    ({s ∈ S | s ≤ s₀}).Nonempty ∧ DirectedOn (· ≥ ·) {s ∈ S | s ≤ s₀} ∧
      IsGLB {s ∈ S | s ≤ s₀} 0 := by
  refine ⟨⟨s₀, hs₀, le_rfl⟩, ?_, ⟨fun s hs ↦ hglb.1 hs.1, fun w hw ↦ hglb.2 fun s hs ↦ ?_⟩⟩
  · rintro s₁ ⟨hs₁, hle₁⟩ s₂ ⟨hs₂, _⟩; obtain ⟨s₃, hs₃, h₃₁, h₃₂⟩ := hdir s₁ hs₁ s₂ hs₂
    exact ⟨s₃, ⟨hs₃, h₃₁.trans hle₁⟩, h₃₁, h₃₂⟩
  · obtain ⟨s', hs', h₁, h₂⟩ := hdir s hs s₀ hs₀; exact (hw ⟨hs', h₂⟩).trans h₁

private lemma exists_net_of_isGLB_zero.{u} {X : Type u} [Preorder X] [Zero X] {S : Set X}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≥ ·) S) (hglb : IsGLB S 0) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (z : Λ → X),
      Set.range z = S ∧ VectorLattice.TendstoDown z 0 := by
  obtain ⟨s₀, hs₀⟩ := hne
  let Λ : Type u := (↥S)ᵒᵈ
  have hneΛ : Nonempty Λ := ⟨OrderDual.toDual ⟨s₀, hs₀⟩⟩
  have hdirΛ : IsDirectedOrder Λ := ⟨fun β₁ β₂ ↦ by
    obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ (OrderDual.ofDual β₁).2 _ (OrderDual.ofDual β₂).2
    exact ⟨OrderDual.toDual ⟨s₃, hs₃⟩, h₁, h₂⟩⟩
  let z : Λ → X := fun β ↦ (OrderDual.ofDual β).1
  have hrange : Set.range z = S := by
    ext x; exact ⟨by rintro ⟨β, rfl⟩; exact (OrderDual.ofDual β).2,
      fun hx ↦ ⟨OrderDual.toDual ⟨x, hx⟩, rfl⟩⟩
  exact ⟨Λ, inferInstance, hneΛ, hdirΛ, z, hrange, ⟨fun _ _ h ↦ h, hrange.symm ▸ hglb⟩⟩

section OgasawaraBand
universe u v
variable {X : Type u} {Y : Type v}
  [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
  [AddCommGroup Y] [ConditionallyCompleteLattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y]

/-- Downward-directed infimum characterization of order continuity for a positive operator
`0 ≤ T` in `OrderBoundedLinearMap ℝ X Y`. -/
theorem isOrderContinuous_iff_isGLB_image_zero {T : OrderBoundedLinearMap ℝ X Y} (hT0 : 0 ≤ T) :
    VectorLattice.IsOrderContinuous (T : X → Y) ↔
      ∀ ⦃S : Set X⦄, S.Nonempty → DirectedOn (· ≥ ·) S → IsGLB S 0 → IsGLB (T '' S) 0 := by
  refine ⟨fun hT S hne hdir hglb ↦ ⟨by rintro _ ⟨s, hs, rfl⟩; exact hT0 (hglb.1 hs), fun b hb ↦ ?_⟩,
    fun hglb_map Γ _ _ _ x a hx ↦ ?_⟩
  · obtain ⟨Λ, _, _, _, z, hrange, hdown⟩ := exists_net_of_isGLB_zero hne hdir hglb
    have hTconv : VectorLattice.OrderTendsto (fun β ↦ T (z β)) 0 := by
      simpa only [Function.comp_def, map_zero] using
        VectorLattice.isOrderContinuous_iff.mp hT z 0
          (VectorLattice.OrderTendsto.of_tendstoDown hdown)
    exact _root_.VectorLattice.OrderTendsto.ge_of_forall_ge hTconv fun β ↦
      hb ⟨z β, hrange ▸ ⟨β, rfl⟩, rfl⟩
  · obtain ⟨S, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hx
    have hdir_img : DirectedOn (· ≥ ·) (T '' S) := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir s₁ hs₁ s₂ hs₂
      exact ⟨T s₃, ⟨s₃, hs₃, rfl⟩, monotone_of_nonneg hT0 h₁, monotone_of_nonneg hT0 h₂⟩
    refine VectorLattice.orderTendsto_iff.mpr
      ⟨T '' S, hne.image T, hdir_img, hglb_map hne hdir hglb, ?_⟩
    rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound s hs
    refine ⟨α₀, fun α hα ↦ ?_⟩
    calc |T (x α) - T a| = |T (x α - a)| := by rw [← map_sub]
      _ ≤ |T| |x α - a| := abs_apply_le_abs_abs T (x α - a)
      _ = T |x α - a| := by rw [abs_of_nonneg hT0]
      _ ≤ T s := monotone_of_nonneg hT0 (hα₀ α hα)

/-- **Ogasawara's positive-part closure**: if `T ∈ orderContinuousSubmodule X Y`, then
`T⁺ ∈ orderContinuousSubmodule X Y`. -/
theorem posPart_mem_orderContinuousSubmodule {T : OrderBoundedLinearMap ℝ X Y}
    (hT : T ∈ orderContinuousSubmodule X Y) : T⁺ ∈ orderContinuousSubmodule X Y := by
  rw [mem_orderContinuousSubmodule_iff] at hT ⊢
  refine (isOrderContinuous_iff_isGLB_image_zero (posPart_nonneg T)).mpr fun S ⟨s₀, hs₀⟩ hdir hglb ↦
    ⟨by rintro _ ⟨s, hs, rfl⟩; exact posPart_nonneg T (hglb.1 hs), fun b hb ↦ ?_⟩
  have hs₀0 : 0 ≤ s₀ := hglb.1 hs₀
  obtain ⟨hne₀, hdir₀, hglb₀⟩ := isGLB_restricted_zero hs₀ hdir hglb
  obtain ⟨Λ, _, _, _, z, hrange, hdown⟩ := exists_net_of_isGLB_zero hne₀ hdir₀ hglb₀
  have hu_bound : ∀ u ∈ Set.Icc 0 s₀, T u ≤ T⁺ s₀ - b := fun u ⟨hu0, hus₀⟩ ↦ by
    let g : Λ → X := fun β ↦ (u - z β)⁺
    have hg_conv : VectorLattice.OrderTendsto g u :=
      VectorLattice.OrderTendsto.of_net z hdown fun β ↦ ⟨β, fun α hα ↦ by
        have hdiff : |(u - z α)⁺ - u| = u ⊓ z α := by
          rw [abs_sub_comm, sub_posPart_sub_eq_inf, abs_of_nonneg (le_inf hu0 (hdown.nonneg α))]
        exact hdiff.trans_le (inf_le_right.trans (hdown.antitone hα))⟩
    refine _root_.VectorLattice.OrderTendsto.le_of_forall_le
      (VectorLattice.isOrderContinuous_iff.mp hT g u hg_conv) fun β ↦ ?_
    have hz_mem : z β ∈ {s ∈ S | s ≤ s₀} := hrange ▸ ⟨β, rfl⟩
    obtain ⟨hsβ_mem, hsβ_le⟩ := hz_mem
    have hgβ_le : g β ≤ s₀ - z β := sup_le (sub_le_sub_right hus₀ (z β)) (sub_nonneg.mpr hsβ_le)
    have hpos_le : T⁺ (z β) ≤ T⁺ s₀ - T (g β) :=
      (isLUB_posPart_apply T (hglb.1 hsβ_mem)).2 <| by
        rintro _ ⟨v, ⟨hv0, hvs⟩, rfl⟩; refine le_sub_iff_add_le'.mpr ?_; rw [← map_add]
        exact (isLUB_posPart_apply T hs₀0).1 ⟨g β + v, ⟨add_nonneg (posPart_nonneg _) hv0,
          (add_le_add hgβ_le hvs).trans_eq (sub_add_cancel s₀ (z β))⟩, rfl⟩
    exact le_sub_comm.mp ((hb ⟨z β, hsβ_mem, rfl⟩).trans hpos_le)
  exact (le_sub_self_iff (T⁺ s₀)).mp
    ((isLUB_posPart_apply T hs₀0).2 (by rintro _ ⟨u, hu, rfl⟩; exact hu_bound u hu))

/-- `orderContinuousSubmodule X Y` is closed under negative parts `T⁻`. -/
theorem negPart_mem_orderContinuousSubmodule {T : OrderBoundedLinearMap ℝ X Y}
    (hT : T ∈ orderContinuousSubmodule X Y) : T⁻ ∈ orderContinuousSubmodule X Y :=
  posPart_neg T ▸ posPart_mem_orderContinuousSubmodule ((orderContinuousSubmodule X Y).neg_mem hT)

/-- `orderContinuousSubmodule X Y` is closed under Kantorovich modulus `|T|`. -/
theorem abs_mem_orderContinuousSubmodule {T : OrderBoundedLinearMap ℝ X Y}
    (hT : T ∈ orderContinuousSubmodule X Y) : |T| ∈ orderContinuousSubmodule X Y :=
  posPart_add_negPart T ▸ (orderContinuousSubmodule X Y).add_mem
    (posPart_mem_orderContinuousSubmodule hT) (negPart_mem_orderContinuousSubmodule hT)

/-- `orderContinuousSubmodule X Y` is an order ideal of `OrderBoundedLinearMap ℝ X Y`. -/
theorem isOrderIdeal_orderContinuousSubmodule :
    VectorLattice.IsOrderIdeal (orderContinuousSubmodule X Y) := by
  intro S T hST hT
  have hTabs : VectorLattice.IsOrderContinuous ⇑|T| :=
    mem_orderContinuousSubmodule_iff.mp (abs_mem_orderContinuousSubmodule hT)
  rw [mem_orderContinuousSubmodule_iff, VectorLattice.isOrderContinuous_iff]
  intro Γ _ _ _ x a hx
  have hx_abs : VectorLattice.OrderTendsto (fun α ↦ |x α - a|) 0 := by
    simpa only [sub_self, abs_zero] using (hx.sub (VectorLattice.orderTendsto_const a)).abs
  have h0 : (|T| : OrderBoundedLinearMap ℝ X Y) 0 = 0 := map_zero |T|
  have hT_zero : VectorLattice.OrderTendsto (fun α ↦ |T| |x α - a|) 0 := by
    simpa only [Function.comp_def, h0] using
      VectorLattice.isOrderContinuous_iff.mp hTabs (fun α ↦ |x α - a|) 0 hx_abs
  obtain ⟨W, hWne, hWdir, hWglb, hWbound⟩ := VectorLattice.orderTendsto_iff.mp hT_zero
  refine VectorLattice.orderTendsto_iff.mpr ⟨W, hWne, hWdir, hWglb, fun w hw ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hWbound w hw
  refine ⟨α₀, fun α hα ↦ ?_⟩
  calc |S (x α) - S a| = |S (x α - a)| := by rw [← map_sub]
    _ ≤ |S| |x α - a| := abs_apply_le_abs_abs S (x α - a)
    _ ≤ |T| |x α - a| := hST (abs_nonneg (x α - a))
    _ ≤ w := (le_abs_self _).trans (by simpa only [sub_zero] using hα₀ α hα)

/-- `orderContinuousSubmodule X Y` is closed under binary suprema `⊔`. -/
theorem sup_mem_orderContinuousSubmodule {S T : OrderBoundedLinearMap ℝ X Y}
    (hS : S ∈ orderContinuousSubmodule X Y) (hT : T ∈ orderContinuousSubmodule X Y) :
    S ⊔ T ∈ orderContinuousSubmodule X Y := isOrderIdeal_orderContinuousSubmodule.sup_mem hS hT

/-- `orderContinuousSubmodule X Y` is closed under binary infima `⊓`. -/
theorem inf_mem_orderContinuousSubmodule {S T : OrderBoundedLinearMap ℝ X Y}
    (hS : S ∈ orderContinuousSubmodule X Y) (hT : T ∈ orderContinuousSubmodule X Y) :
    S ⊓ T ∈ orderContinuousSubmodule X Y := isOrderIdeal_orderContinuousSubmodule.inf_mem hS hT

/-- **Ogasawara's Band Theorem**: when `Y` is a Dedekind complete real vector lattice, the space
`orderContinuousSubmodule X Y` ($\mathcal{L}_n(X, Y)$) of order-continuous order-bounded linear
operators is a band in `OrderBoundedLinearMap ℝ X Y` ($\mathcal{L}_b(X, Y)$). -/
theorem isBand_orderContinuousSubmodule :
    VectorLattice.IsBand (orderContinuousSubmodule X Y) := by
  refine VectorLattice.isBand_iff_nonneg.mpr
    ⟨isOrderIdeal_orderContinuousSubmodule, fun 𝒜 U h𝒜 hUlub ↦ ?_⟩
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · have hle : U ≤ U - |U| := hUlub.2 fun _ h ↦ h.elim
    have h0 : |U| = 0 := le_antisymm (by simpa using sub_le_sub_left hle U) (abs_nonneg U)
    exact (le_antisymm ((le_abs_self U).trans_eq h0)
      (neg_nonpos.mp ((neg_le_abs U).trans_eq h0))) ▸ (orderContinuousSubmodule X Y).zero_mem
  · classical
    let 𝒜fin : Set (OrderBoundedLinearMap ℝ X Y) :=
      {V | ∃ (s : Finset (OrderBoundedLinearMap ℝ X Y)) (hs : s.Nonempty),
        (↑s : Set (OrderBoundedLinearMap ℝ X Y)) ⊆ 𝒜 ∧ V = s.sup' hs id}
    have hfin_mem : ∀ V ∈ 𝒜fin, V ∈ orderContinuousSubmodule X Y ∧ 0 ≤ V := by
      rintro _ ⟨s, hs, hs𝒜, rfl⟩
      refine ⟨Finset.sup'_induction hs id (fun _ h₁ _ h₂ ↦ sup_mem_orderContinuousSubmodule h₁ h₂)
        (fun T hT ↦ (h𝒜 T (hs𝒜 hT)).1), ?_⟩
      obtain ⟨T₁, hT₁⟩ := hs; exact (h𝒜 T₁ (hs𝒜 hT₁)).2.trans (Finset.le_sup' id hT₁)
    have hne_f : 𝒜fin.Nonempty :=
      ⟨T₀, {T₀}, Finset.singleton_nonempty T₀, by simp [hT₀], (Finset.sup'_singleton id).symm⟩
    have hdir_f : DirectedOn (· ≤ ·) 𝒜fin := by
      rintro _ ⟨s₁, hs₁, h₁, rfl⟩ _ ⟨s₂, hs₂, h₂, rfl⟩
      exact ⟨(s₁ ∪ s₂).sup' (hs₁.mono Finset.subset_union_left) id,
        ⟨s₁ ∪ s₂, hs₁.mono Finset.subset_union_left,
          by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, rfl⟩,
        Finset.sup'_mono id Finset.subset_union_left hs₁,
        Finset.sup'_mono id Finset.subset_union_right hs₂⟩
    have hlub_f : IsLUB 𝒜fin U :=
      ⟨by rintro _ ⟨s, hs, hs𝒜, rfl⟩; exact Finset.sup'_le hs id fun T hT ↦ hUlub.1 (hs𝒜 hT),
       fun W hW ↦ hUlub.2 fun T hT ↦ hW ⟨{T}, Finset.singleton_nonempty T, by simp [hT],
         (Finset.sup'_singleton id).symm⟩⟩
    have hbdd_f : BddAbove 𝒜fin := ⟨U, hlub_f.1⟩
    have hsSup_eq : sSup 𝒜fin = U := (isLUB_csSup hne_f hbdd_f).unique hlub_f
    have hU0 : 0 ≤ U := (h𝒜 T₀ hT₀).2.trans (hUlub.1 hT₀)
    rw [mem_orderContinuousSubmodule_iff]
    refine (isOrderContinuous_iff_isGLB_image_zero hU0).mpr fun S ⟨s₀, hs₀⟩ hdir hglb ↦
      ⟨by rintro _ ⟨s, hs, rfl⟩; exact hU0 (hglb.1 hs), fun b hb ↦ ?_⟩
    have hs₀0 : 0 ≤ s₀ := hglb.1 hs₀
    obtain ⟨hne₀, hdir₀, hglb₀⟩ := isGLB_restricted_zero hs₀ hdir hglb
    have hT_le : ∀ V ∈ 𝒜fin, V s₀ ≤ U s₀ - b := fun V hV ↦ by
      obtain ⟨hV_mem, hV0⟩ := hfin_mem V hV
      have hUV : 0 ≤ U - V := sub_nonneg.mpr (hlub_f.1 hV)
      have hV_glb := (isOrderContinuous_iff_isGLB_image_zero hV0).mp
        (mem_orderContinuousSubmodule_iff.mp hV_mem) hne₀ hdir₀ hglb₀
      have hsub_le : b - (U - V) s₀ ≤ 0 := hV_glb.2 <| by
        rintro _ ⟨s, ⟨hsS, hss₀⟩, rfl⟩; refine sub_le_iff_le_add'.mpr ?_
        calc b ≤ U s := hb ⟨s, hsS, rfl⟩
          _ = (U - V) s + V s := by rw [sub_apply, sub_add_cancel]
          _ ≤ (U - V) s₀ + V s := add_le_add_left (monotone_of_nonneg hUV hss₀) (V s)
      rw [sub_apply] at hsub_le; exact le_sub_comm.mp (sub_nonpos.mp hsub_le)
    exact (le_sub_self_iff (U s₀)).mp
      ((hsSup_eq ▸ isLUB_csSup_apply_directed hne_f hbdd_f hdir_f hs₀0).2
        (by rintro _ ⟨V, hV, rfl⟩; exact hT_le V hV))

/-- **Ogasawara's Projection-Band Corollary**: when `Y` is Dedekind complete,
`orderContinuousSubmodule X Y` is a projection band in `OrderBoundedLinearMap ℝ X Y`. -/
theorem isProjectionBand_orderContinuousSubmodule :
    VectorLattice.IsProjectionBand (orderContinuousSubmodule X Y) :=
  VectorLattice.isProjectionBand_of_conditionallyCompleteLattice isBand_orderContinuousSubmodule

end OgasawaraBand

/-! ### Section 4: Unital Dedekind Complete Operator Algebra and Order-Continuous Multiplication -/

section OperatorMulOne
variable {R X : Type*} [Semiring R] [AddCommMonoid X] [Preorder X] [Module R X]

/-- Multiplicative identity `1 = id` on `OrderBoundedLinearMap R X X`. -/
instance instOne : One (OrderBoundedLinearMap R X X) :=
  ⟨⟨LinearMap.id, LinearMap.isOrderBounded_id⟩⟩

lemma one_def : (1 : OrderBoundedLinearMap R X X) = ⟨LinearMap.id, LinearMap.isOrderBounded_id⟩ :=
  rfl

@[simp, grind =] lemma coe_one : ⇑(1 : OrderBoundedLinearMap R X X) = id := rfl

@[simp, grind =] lemma one_apply (x : X) : (1 : OrderBoundedLinearMap R X X) x = x := rfl

@[simp, grind =] lemma toLinearMap_one :
    (1 : OrderBoundedLinearMap R X X).toLinearMap = LinearMap.id := rfl

/-- Composition multiplication `S * T = S.comp T` on `OrderBoundedLinearMap R X X`. -/
instance instMul : Mul (OrderBoundedLinearMap R X X) := ⟨PaperLib.OrderBoundedLinearMap.comp⟩

lemma mul_def (S T : OrderBoundedLinearMap R X X) : S * T = S.comp T := rfl

@[simp, grind =] lemma coe_mul (S T : OrderBoundedLinearMap R X X) : ⇑(S * T) = S ∘ T := rfl

@[simp, grind =] lemma mul_apply (S T : OrderBoundedLinearMap R X X) (x : X) :
    (S * T) x = S (T x) := rfl

@[simp, grind =] lemma toLinearMap_mul (S T : OrderBoundedLinearMap R X X) :
    (S * T).toLinearMap = S.toLinearMap.comp T.toLinearMap := rfl
end OperatorMulOne

section OperatorRing
variable {R X : Type*} [Semiring R] [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module R X]

/-- Unital ring structure on `OrderBoundedLinearMap R X X` under operator composition. -/
instance instRing : Ring (OrderBoundedLinearMap R X X) :=
  { (inferInstance : AddCommGroup (OrderBoundedLinearMap R X X)), instOne, instMul with
    one_mul := fun _ ↦ ext fun _ ↦ rfl, mul_one := fun _ ↦ ext fun _ ↦ rfl
    mul_assoc := fun _ _ _ ↦ ext fun _ ↦ rfl, left_distrib := fun S _ _ ↦ ext fun _ ↦ map_add S _ _
    right_distrib := fun _ _ _ ↦ ext fun _ ↦ rfl, zero_mul := fun _ ↦ ext fun _ ↦ rfl
    mul_zero := fun S ↦ ext fun _ ↦ map_zero S }
end OperatorRing

section OperatorAlgebra
variable {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X]

/-- Unital `ℝ`-algebra structure on `OrderBoundedLinearMap ℝ X X` with
`algebraMap ℝ _ r = r • 1`. -/
instance instAlgebra : Algebra ℝ (OrderBoundedLinearMap ℝ X X) where
  algebraMap :=
    { toFun := fun r ↦ r • 1, map_one' := one_smul ℝ 1
      map_mul' := fun r s ↦ ext fun x ↦ mul_smul r s x, map_zero' := zero_smul ℝ 1
      map_add' := fun r s ↦ add_smul r s 1 }
  commutes' r T := ext fun x ↦ (map_smul T r x).symm
  smul_def' _ _ := ext fun _ ↦ rfl

@[simp, grind =] lemma algebraMap_apply_apply (r : ℝ) (x : X) :
    algebraMap ℝ (OrderBoundedLinearMap ℝ X X) r x = r • x := rfl
end OperatorAlgebra

section OrderedOperatorAlgebra
variable {R X : Type*} [Semiring R] [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module R X]

/-- `0 ≤ 1` in `OrderBoundedLinearMap R X X`. -/
instance instZeroLEOneClass : ZeroLEOneClass (OrderBoundedLinearMap R X X) := ⟨fun _ hx ↦ hx⟩

/-- Composition of nonnegative order-bounded linear endomorphisms is nonnegative. -/
theorem mul_nonneg {S T : OrderBoundedLinearMap R X X} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    0 ≤ S * T := fun _ hx ↦ hS (hT hx)
end OrderedOperatorAlgebra

section ModulusSubmultiplicativity
variable {K X Y Z : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module K X] [PosSMulMono K X]
  [AddCommGroup Y] [ConditionallyCompleteLattice Y] [IsOrderedAddMonoid Y]
  [Module K Y] [PosSMulMono K Y]
  [AddCommGroup Z] [ConditionallyCompleteLattice Z] [IsOrderedAddMonoid Z]
  [Module K Z] [PosSMulMono K Z]

/-- Submultiplicativity of the Kantorovich modulus under composition:
`|S.comp T| ≤ |S|.comp |T|`. -/
theorem abs_comp_le (S : OrderBoundedLinearMap K Y Z) (T : OrderBoundedLinearMap K X Y) :
    |S.comp T| ≤ |S|.comp |T| := fun x hx ↦
  (isLUB_abs_apply (S.comp T) hx).2 <| by
    rintro _ ⟨y, hy, rfl⟩
    exact (abs_apply_le_abs_abs S (T y)).trans
      ((monotone_of_nonneg (abs_nonneg S) (abs_apply_le_abs_abs T y)).trans
        (monotone_of_nonneg (abs_nonneg S) (monotone_of_nonneg (abs_nonneg T) hy)))
end ModulusSubmultiplicativity

section ModulusMul
variable {K X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
  [Module K X] [PosSMulMono K X]

/-- Submultiplicativity of the Kantorovich modulus on `OrderBoundedLinearMap K X X`:
`|A * B| ≤ |A| * |B|`. -/
theorem abs_mul_le (A B : OrderBoundedLinearMap K X X) : |A * B| ≤ |A| * |B| := abs_comp_le A B
end ModulusMul

section OrderContinuousSubalgebraDefs
variable (X : Type*) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X]

/-- Unital `ℝ`-subalgebra $\mathcal{L}_n(X)$ of `OrderBoundedLinearMap ℝ X X` consisting of
order-continuous order-bounded linear endomorphisms. -/
def orderContinuousSubalgebra : Subalgebra ℝ (OrderBoundedLinearMap ℝ X X) :=
  { orderContinuousSubmodule X X with
    one_mem' := VectorLattice.IsOrderContinuous.id
    mul_mem' := fun hS hT ↦ hS.comp hT
    algebraMap_mem' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (orderContinuousSubmodule X X).smul_mem r VectorLattice.IsOrderContinuous.id }

lemma orderContinuousSubalgebra_def :
    (orderContinuousSubalgebra X : Set (OrderBoundedLinearMap ℝ X X)) =
      {T : OrderBoundedLinearMap ℝ X X | VectorLattice.IsOrderContinuous (T : X → X)} := rfl

/-- The underlying `Submodule ℝ` of `orderContinuousSubalgebra X` is
`orderContinuousSubmodule X X`. -/
@[simp, grind =] lemma toSubmodule_orderContinuousSubalgebra :
    Subalgebra.toSubmodule (orderContinuousSubalgebra X) = orderContinuousSubmodule X X := rfl

variable {X} in
/-- Membership in `OrderBoundedLinearMap.orderContinuousSubalgebra X` unfolds to
`VectorLattice.IsOrderContinuous (T : X → X)`. -/
@[simp, grind =] lemma mem_orderContinuousSubalgebra_iff {T : OrderBoundedLinearMap ℝ X X} :
    T ∈ orderContinuousSubalgebra X ↔ VectorLattice.IsOrderContinuous (T : X → X) := Iff.rfl
end OrderContinuousSubalgebraDefs

section DedekindCompleteOperatorAlgebra
variable {X : Type*} [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X]

/-- `orderContinuousSubalgebra X` is closed under positive parts `T⁺`. -/
theorem posPart_mem_orderContinuousSubalgebra {T : OrderBoundedLinearMap ℝ X X}
    (hT : T ∈ orderContinuousSubalgebra X) : T⁺ ∈ orderContinuousSubalgebra X :=
  posPart_mem_orderContinuousSubmodule hT

/-- `orderContinuousSubalgebra X` is closed under negative parts `T⁻`. -/
theorem negPart_mem_orderContinuousSubalgebra {T : OrderBoundedLinearMap ℝ X X}
    (hT : T ∈ orderContinuousSubalgebra X) : T⁻ ∈ orderContinuousSubalgebra X :=
  negPart_mem_orderContinuousSubmodule hT

/-- `orderContinuousSubalgebra X` is closed under Kantorovich modulus `|T|`. -/
theorem abs_mem_orderContinuousSubalgebra {T : OrderBoundedLinearMap ℝ X X}
    (hT : T ∈ orderContinuousSubalgebra X) : |T| ∈ orderContinuousSubalgebra X :=
  abs_mem_orderContinuousSubmodule hT

/-- `orderContinuousSubalgebra X` is closed under binary suprema `⊔`. -/
theorem sup_mem_orderContinuousSubalgebra {S T : OrderBoundedLinearMap ℝ X X}
    (hS : S ∈ orderContinuousSubalgebra X) (hT : T ∈ orderContinuousSubalgebra X) :
    S ⊔ T ∈ orderContinuousSubalgebra X := sup_mem_orderContinuousSubmodule hS hT

/-- `orderContinuousSubalgebra X` is closed under binary infima `⊓`. -/
theorem inf_mem_orderContinuousSubalgebra {S T : OrderBoundedLinearMap ℝ X X}
    (hS : S ∈ orderContinuousSubalgebra X) (hT : T ∈ orderContinuousSubalgebra X) :
    S ⊓ T ∈ orderContinuousSubalgebra X := inf_mem_orderContinuousSubmodule hS hT

/-- **Right order-continuity of multiplication at `0`**: if `A_α →^o 0` in
`OrderBoundedLinearMap ℝ X X`, then `A_α * B →^o 0` for every `B : OrderBoundedLinearMap ℝ X X`. -/
theorem orderTendsto_mul_right_zero {Γ : Type*} [Preorder Γ]
    {A : Γ → OrderBoundedLinearMap ℝ X X} (hA : VectorLattice.OrderTendsto A 0)
    (B : OrderBoundedLinearMap ℝ X X) :
    VectorLattice.OrderTendsto (fun α ↦ A α * B) 0 := by
  obtain ⟨𝒮, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hA
  have hdir' : DirectedOn (· ≥ ·) ((· * |B|) '' 𝒮) := by
    rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩; obtain ⟨S₃, hS₃, h₁, h₂⟩ := hdir S₁ hS₁ S₂ hS₂
    exact ⟨S₃ * |B|, ⟨S₃, hS₃, rfl⟩,
      fun _ hx ↦ h₁ (abs_nonneg B hx), fun _ hx ↦ h₂ (abs_nonneg B hx)⟩
  have hglb' : IsGLB ((· * |B|) '' 𝒮) 0 :=
    (isGLB_zero_iff_forall_nonneg (hne.image _) hdir').mpr fun x hx ↦ by
      have himg : ((fun T : OrderBoundedLinearMap ℝ X X ↦ T x) '' ((· * |B|) '' 𝒮)) =
          (fun S : OrderBoundedLinearMap ℝ X X ↦ S (|B| x)) '' 𝒮 := by rw [Set.image_image]; rfl
      rw [himg]
      exact (isGLB_zero_iff_forall_nonneg hne hdir).mp hglb (|B| x) (abs_nonneg B hx)
  refine VectorLattice.orderTendsto_iff.mpr ⟨(· * |B|) '' 𝒮, hne.image _, hdir', hglb', ?_⟩
  rintro _ ⟨S, hS, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound S hS; refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [sub_zero]; have hle : |A α| ≤ S := by simpa only [sub_zero] using hα₀ α hα
  exact (abs_mul_le (A α) B).trans fun x hx ↦ hle (abs_nonneg B hx)

/-- **Right order-continuity of multiplication**: if `A_α →^o A₀` in `OrderBoundedLinearMap ℝ X X`,
then `A_α * B →^o A₀ * B` for every `B : OrderBoundedLinearMap ℝ X X`. -/
theorem orderTendsto_mul_right {Γ : Type*} [Preorder Γ]
    {A : Γ → OrderBoundedLinearMap ℝ X X} {A₀ : OrderBoundedLinearMap ℝ X X}
    (hA : VectorLattice.OrderTendsto A A₀) (B : OrderBoundedLinearMap ℝ X X) :
    VectorLattice.OrderTendsto (fun α ↦ A α * B) (A₀ * B) := by
  rw [_root_.VectorLattice.orderTendsto_sub_zero_iff] at hA ⊢
  simpa only [sub_mul] using orderTendsto_mul_right_zero hA B

/-- Right multiplication `(· * B)` on `OrderBoundedLinearMap ℝ X X` is order continuous for every
`B : OrderBoundedLinearMap ℝ X X`. -/
theorem isOrderContinuous_mul_right (B : OrderBoundedLinearMap ℝ X X) :
    VectorLattice.IsOrderContinuous (fun A : OrderBoundedLinearMap ℝ X X ↦ A * B) :=
  fun _ _ _ _ _ _ hA ↦ orderTendsto_mul_right hA B

/-- **Left order-continuity of multiplication at `0` by `T ∈ orderContinuousSubmodule X X`**: if
`T` is order continuous and `B_α →^o 0` in `OrderBoundedLinearMap ℝ X X`, then `T * B_α →^o 0`. -/
theorem orderTendsto_mul_left_zero {Γ : Type*} [Preorder Γ]
    {T : OrderBoundedLinearMap ℝ X X} (hT : T ∈ orderContinuousSubmodule X X)
    {B : Γ → OrderBoundedLinearMap ℝ X X} (hB : VectorLattice.OrderTendsto B 0) :
    VectorLattice.OrderTendsto (fun α ↦ T * B α) 0 := by
  have hTabs : VectorLattice.IsOrderContinuous ⇑|T| :=
    mem_orderContinuousSubmodule_iff.mp (abs_mem_orderContinuousSubmodule hT)
  obtain ⟨𝒮, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hB
  have hdir' : DirectedOn (· ≥ ·) ((|T| * ·) '' 𝒮) := by
    rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩; obtain ⟨S₃, hS₃, h₁, h₂⟩ := hdir S₁ hS₁ S₂ hS₂
    exact ⟨|T| * S₃, ⟨S₃, hS₃, rfl⟩,
      fun _ hx ↦ monotone_of_nonneg (abs_nonneg T) (h₁ hx),
      fun _ hx ↦ monotone_of_nonneg (abs_nonneg T) (h₂ hx)⟩
  have hglb' : IsGLB ((|T| * ·) '' 𝒮) 0 :=
    (isGLB_zero_iff_forall_nonneg (hne.image _) hdir').mpr fun x hx ↦ by
      have himg : ((fun U : OrderBoundedLinearMap ℝ X X ↦ U x) '' ((|T| * ·) '' 𝒮)) =
          ⇑|T| '' ((fun S : OrderBoundedLinearMap ℝ X X ↦ S x) '' 𝒮) := by ext y; simp
      rw [himg]
      have hdir_x : DirectedOn (· ≥ ·) ((fun S : OrderBoundedLinearMap ℝ X X ↦ S x) '' 𝒮) := by
        rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩; obtain ⟨S₃, hS₃, h₁, h₂⟩ := hdir S₁ hS₁ S₂ hS₂
        exact ⟨S₃ x, ⟨S₃, hS₃, rfl⟩, h₁ hx, h₂ hx⟩
      exact (isOrderContinuous_iff_isGLB_image_zero (abs_nonneg T)).mp hTabs
        (hne.image _) hdir_x ((isGLB_zero_iff_forall_nonneg hne hdir).mp hglb x hx)
  refine VectorLattice.orderTendsto_iff.mpr ⟨(|T| * ·) '' 𝒮, hne.image _, hdir', hglb', ?_⟩
  rintro _ ⟨S, hS, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound S hS; refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [sub_zero]; have hle : |B α| ≤ S := by simpa only [sub_zero] using hα₀ α hα
  exact (abs_mul_le T (B α)).trans fun x hx ↦ monotone_of_nonneg (abs_nonneg T) (hle hx)

/-- **Left order-continuity of multiplication by `T ∈ orderContinuousSubmodule X X`**: if `T` is
order continuous and `B_α →^o B₀` in `OrderBoundedLinearMap ℝ X X`, then `T * B_α →^o T * B₀`. -/
theorem orderTendsto_mul_left {Γ : Type*} [Preorder Γ]
    {T : OrderBoundedLinearMap ℝ X X} (hT : T ∈ orderContinuousSubmodule X X)
    {B : Γ → OrderBoundedLinearMap ℝ X X} {B₀ : OrderBoundedLinearMap ℝ X X}
    (hB : VectorLattice.OrderTendsto B B₀) :
    VectorLattice.OrderTendsto (fun α ↦ T * B α) (T * B₀) := by
  rw [_root_.VectorLattice.orderTendsto_sub_zero_iff] at hB ⊢
  simpa only [mul_sub] using orderTendsto_mul_left_zero hT hB

/-- Left multiplication `(T * ·)` on `OrderBoundedLinearMap ℝ X X` is order continuous whenever
`T ∈ orderContinuousSubmodule X X`. -/
theorem isOrderContinuous_mul_left {T : OrderBoundedLinearMap ℝ X X}
    (hT : T ∈ orderContinuousSubmodule X X) :
    VectorLattice.IsOrderContinuous (fun B : OrderBoundedLinearMap ℝ X X ↦ T * B) :=
  fun _ _ _ _ _ _ hB ↦ orderTendsto_mul_left hT hB

end DedekindCompleteOperatorAlgebra
end OrderBoundedLinearMap

/-! ### Section 5: Coordinate Decomposition of Finite-Rank Order-Continuous Operators & Witnesses -/

namespace VectorLattice
open PaperLib.VectorLattice
section FiniteRankDecomposition

private lemma abs_sum_le_sum_abs {ι E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (s : Finset ι) (g : ι → E) : |∑ i ∈ s, g i| ≤ ∑ i ∈ s, |g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add_right ih |g a|)

private lemma not_orderTendsto_zero_of_l1_sphere {Y Δ : Type*}
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    [IsArchimedeanLatticeGroup Y] [Preorder Δ] [Nonempty Δ] [IsDirectedOrder Δ]
    {R : Submodule ℝ Y} {m : ℕ} (b : Module.Basis (Fin m) ℝ R)
    {d : Δ → Fin m → ℝ} (hd : ∀ δ : Δ, ∑ j : Fin m, |d δ j| = 1)
    (hconv : OrderTendsto (fun δ : Δ ↦ ∑ j : Fin m, d δ j • (b j : Y)) 0) :
    False := by
  let K : Set (Fin m → ℝ) := {v | ∑ j : Fin m, |v j| = 1}
  have hcont : Continuous (fun v : Fin m → ℝ ↦ ∑ j : Fin m, |v j|) := by
    have h (s : Finset (Fin m)) : Continuous (fun v : Fin m → ℝ ↦ ∑ j ∈ s, |v j|) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hsum : (fun v : Fin m → ℝ ↦ ∑ j ∈ insert a s, |v j|) =
            fun v ↦ |v a| + ∑ j ∈ s, |v j| := funext fun _ ↦ Finset.sum_insert ha
        rw [hsum]; exact Continuous.add ((continuous_apply a).abs) ih
    exact h Finset.univ
  have hK_sub : K ⊆ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1) := fun v hv j _ ↦
    abs_le.mp ((Finset.single_le_sum (fun i _ ↦ abs_nonneg (v i)) (Finset.mem_univ j)).trans_eq hv)
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_singleton.preimage hcont) hK_sub
  obtain ⟨dStar, hdStarK, hcl⟩ := hK_compact.exists_clusterPt (f := Filter.map d Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hd)))
  let y : Fin m → Y := fun j ↦ (b j : Y)
  let wStar : Y := ∑ j : Fin m, dStar j • y j
  let u : Y := ∑ j : Fin m, |y j|
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun j _ ↦ abs_nonneg (y j)
  have hw_ne : wStar ≠ 0 := fun hw0 ↦ by
    have hR0 : (∑ j : Fin m, dStar j • b j : R) = 0 :=
      Subtype.ext (by simpa [wStar, y, Submodule.coe_sum, Submodule.coe_smul] using hw0)
    have hd0 := Fintype.linearIndependent_iff.mp b.linearIndependent dStar hR0
    exact zero_ne_one ((by simp [hd0] : ∑ j : Fin m, |dStar j| = 0).symm.trans hdStarK)
  obtain ⟨S, _, _, hglb, hbound⟩ := orderTendsto_iff.mp hconv
  have hle_S : ∀ s ∈ S, |wStar| ≤ s := fun s hs ↦ by
    obtain ⟨δ₀, hδ₀⟩ := hbound s hs
    refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hu0 fun η hη ↦ ?_
    let U : Set (Fin m → ℝ) :=
      Set.pi Set.univ fun j : Fin m ↦ Set.Ioo (dStar j - η) (dStar j + η)
    have hU : U ∈ nhds dStar := set_pi_mem_nhds Set.finite_univ fun j _ ↦
      Ioo_mem_nhds (sub_lt_self _ hη) (lt_add_of_pos_right _ hη)
    obtain ⟨_, hUδ, δ, hδ, rfl⟩ := hcl.neBot.nonempty_of_mem
      (Filter.inter_mem_inf hU (Filter.image_mem_map (Filter.mem_atTop δ₀)))
    have hsum_eq : wStar =
        (∑ j : Fin m, d δ j • y j) + ∑ j : Fin m, (dStar j - d δ j) • y j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul, add_sub_cancel]
    have herr : |∑ j : Fin m, (dStar j - d δ j) • y j| ≤ η • u := by
      calc |∑ j : Fin m, (dStar j - d δ j) • y j|
          ≤ ∑ j : Fin m, |(dStar j - d δ j) • y j| := abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, |dStar j - d δ j| • |y j| :=
            Finset.sum_congr rfl fun _ _ ↦ _root_.VectorLattice.abs_smul _ _
        _ ≤ ∑ j : Fin m, η • |y j| := Finset.sum_le_sum fun j _ ↦ by
            have hj := hUδ j (Set.mem_univ j)
            have hdiff : |dStar j - d δ j| ≤ η :=
              abs_sub_le_iff.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
            have h := smul_nonneg (sub_nonneg.mpr hdiff) (abs_nonneg (y j))
            rwa [sub_smul, sub_nonneg] at h
        _ = η • u := Finset.smul_sum.symm
    conv_lhs => rw [hsum_eq]
    exact (abs_add_le _ _).trans (add_le_add (by simpa only [sub_zero] using hδ₀ δ hδ) herr)
  have hle0 : |wStar| ≤ 0 := hglb.2 hle_S
  exact hw_ne (le_antisymm ((le_abs_self wStar).trans hle0)
    (neg_nonpos.mp ((neg_le_abs wStar).trans hle0)))

private lemma norm_inv_mul_sum_eq_one {m : ℕ} {c : Fin m → ℝ}
    (hpos : 0 < ∑ j : Fin m, |c j|) :
    ∑ j : Fin m, |(∑ i : Fin m, |c i|)⁻¹ * c j| = 1 := by
  calc ∑ j : Fin m, |(∑ i : Fin m, |c i|)⁻¹ * c j|
      = ∑ j : Fin m, (∑ i : Fin m, |c i|)⁻¹ * |c j| :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    _ = (∑ i : Fin m, |c i|)⁻¹ * ∑ j : Fin m, |c j| := (Finset.mul_sum _ _ _).symm
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private theorem exists_basis_decomp_aux {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    [IsArchimedeanLatticeGroup Y]
    {T : X →ₗ[ℝ] Y} (hT : IsOrderContinuous T) (hfin : Module.Finite ℝ (LinearMap.range T)) :
    ∃ (m : ℕ) (y : Fin m → Y) (f : Fin m → X →ₗ[ℝ] ℝ),
      (∀ i, IsOrderContinuous (f i)) ∧ (∀ x : X, T x = ∑ i, f i x • y i) ∧
        (T.IsOrderBounded → ∀ i, (f i).IsOrderBounded) := by
  classical
  let R := LinearMap.range T
  let ι := Module.Free.ChooseBasisIndex ℝ R
  let b : Module.Basis (Fin (Fintype.card ι)) ℝ R :=
    (Module.Free.chooseBasis ℝ R).reindex (Fintype.equivFin ι)
  let m : ℕ := Fintype.card ι
  let y : Fin m → Y := fun i ↦ (b i : Y)
  let f : Fin m → X →ₗ[ℝ] ℝ := fun i ↦ (b.coord i).comp T.rangeRestrict
  have hdecomp : ∀ x : X, T x = ∑ i : Fin m, f i x • y i := fun x ↦ by
    have hrepr : (∑ i : Fin m, f i x • b i : R) = T.rangeRestrict x := b.sum_equivFun _
    simpa [y, Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val hrepr).symm
  have hsmul_mono {a c : ℝ} {s : Y} (hac : a ≤ c) (hs : 0 ≤ s) : a • s ≤ c • s := by
    have h := smul_nonneg (sub_nonneg.mpr hac) hs; rwa [sub_smul, sub_nonneg] at h
  refine ⟨m, y, f, fun i ↦ isOrderContinuous_iff.mpr fun Γ _ _ _ x a hx ↦ ?_, hdecomp,
    fun hTbdd i ↦ ?_⟩
  · let x' : Γ → X := fun α ↦ x α - a
    have hx' : OrderTendsto x' 0 := by simpa only [sub_self] using hx.sub (orderTendsto_const a)
    have hTx' : OrderTendsto (fun α ↦ T (x' α)) 0 := by
      simpa only [Function.comp_def, map_zero] using isOrderContinuous_iff.mp hT x' 0 hx'
    have hpos_dir : DirectedOn (· ≥ ·) {ε : ℝ | 0 < ε} := fun ε₁ h₁ ε₂ h₂ ↦
      ⟨min ε₁ ε₂, show 0 < min ε₁ ε₂ from lt_min h₁ h₂, min_le_left _ _, min_le_right _ _⟩
    have hpos_glb : IsGLB {ε : ℝ | 0 < ε} 0 := ⟨fun _ hε ↦ hε.le, fun w hw ↦
      IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul (zero_le_one' ℝ) fun ε hε ↦ by
        simpa using hw hε⟩
    refine orderTendsto_iff.mpr ⟨{ε : ℝ | 0 < ε}, ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩,
      hpos_dir, hpos_glb, fun ε₀ hε₀ ↦ ?_⟩
    by_contra hnot; push Not at hnot
    let N : Γ → ℝ := fun α ↦ ∑ j : Fin m, |f j (x' α)|
    have hcof : ∀ α₀ : Γ, ∃ α ≥ α₀, ε₀ < N α := fun α₀ ↦ by
      obtain ⟨α, hα, hgt⟩ := hnot α₀; refine ⟨α, hα, lt_of_lt_of_le hgt ?_⟩
      change |f i (x α) - f i a| ≤ N α; rw [← map_sub]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j (x' α))) (Finset.mem_univ i)
    let Δ := {α : Γ // ε₀ < N α}
    let _ : Nonempty Δ := ⟨⟨(hcof (Classical.arbitrary Γ)).choose,
      (hcof (Classical.arbitrary Γ)).choose_spec.2⟩⟩
    have _ : IsDirectedOrder Δ := ⟨fun δ₁ δ₂ ↦ by
      obtain ⟨β, h₁, h₂⟩ := exists_ge_ge δ₁.1 δ₂.1; obtain ⟨γ, hβγ, hγ⟩ := hcof β
      exact ⟨⟨γ, hγ⟩, h₁.trans hβγ, h₂.trans hβγ⟩⟩
    let d : Δ → Fin m → ℝ := fun δ j ↦ (N δ.1)⁻¹ * f j (x' δ.1)
    obtain ⟨S, hSne, hSdir, hSglb, hSbound⟩ := orderTendsto_iff.mp hTx'
    have hε_inv : 0 < ε₀⁻¹ := inv_pos.mpr hε₀
    have hSdir' : DirectedOn (· ≥ ·) ((ε₀⁻¹ • ·) '' S) := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; obtain ⟨s₃, hs₃, h₁, h₂⟩ := hSdir s₁ hs₁ s₂ hs₂
      exact ⟨ε₀⁻¹ • s₃, ⟨s₃, hs₃, rfl⟩,
        smul_le_smul_of_nonneg_left h₁ hε_inv.le, smul_le_smul_of_nonneg_left h₂ hε_inv.le⟩
    refine not_orderTendsto_zero_of_l1_sphere (d := d) b
      (fun δ ↦ norm_inv_mul_sum_eq_one (lt_trans hε₀ δ.2))
      (orderTendsto_iff.mpr ⟨(ε₀⁻¹ • ·) '' S, hSne.image _, hSdir',
        by simpa using _root_.VectorLattice.isGLB_image_smul_of_pos hε_inv hSglb, ?_⟩)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨α_s, hα_s⟩ := hSbound s hs; obtain ⟨γ_s, hγ_ge, hγ_gt⟩ := hcof α_s
    refine ⟨⟨γ_s, hγ_gt⟩, fun δ hδ ↦ ?_⟩
    have hNpos : 0 < N δ.1 := lt_trans hε₀ δ.2
    have hsum_d : ∑ j : Fin m, d δ j • y j = (N δ.1)⁻¹ • T (x' δ.1) := by
      rw [hdecomp (x' δ.1), Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [d]; rw [mul_smul]
    rw [sub_zero, hsum_d, _root_.VectorLattice.abs_smul, abs_of_pos (inv_pos.mpr hNpos)]
    have hTs : |T (x' δ.1)| ≤ s := by simpa only [sub_zero] using hα_s δ.1 (hγ_ge.trans hδ)
    exact (smul_le_smul_of_nonneg_left hTs (inv_nonneg.mpr hNpos.le)).trans
      (hsmul_mono ((inv_le_inv₀ hNpos hε₀).mpr δ.2.le) (hSglb.1 hs))
  · rw [LinearMap.isOrderBounded_iff_bddAbove_Icc_zero]; intro x _; by_contra hnb
    obtain ⟨u, hu0, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp
      ((linearMap_isOrderBounded_iff_vectorLattice.mp hTbdd) (isOrderBoundedSet_Icc 0 x))
    have hex : ∀ n : ℕ, ∃ z ∈ Set.Icc 0 x, (n + 1 : ℝ) ≤ ∑ j : Fin m, |f j z| := fun n ↦ by
      have hnotub : (n + 1 : ℝ) ∉ upperBounds (f i '' Set.Icc 0 x) := fun hub ↦ hnb ⟨n + 1, hub⟩
      simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotub
      obtain ⟨_, ⟨z, hz, rfl⟩, hgt⟩ := hnotub
      exact ⟨z, hz, hgt.le.trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j z)) (Finset.mem_univ i)))⟩
    choose z hz hNz using hex
    let N : ℕ → ℝ := fun n ↦ ∑ j : Fin m, |f j (z n)|
    let d : ℕ → Fin m → ℝ := fun n j ↦ (N n)⁻¹ * f j (z n)
    refine not_orderTendsto_zero_of_l1_sphere b
      (fun n ↦ norm_inv_mul_sum_eq_one (lt_of_lt_of_le (by positivity) (hNz n)))
      (OrderTendsto.of_forall_pos_nat_inv_smul hu0 fun k hk ↦ ⟨k, fun n hn ↦ ?_⟩)
    have hNpos : 0 < N n := lt_of_lt_of_le (by positivity) (hNz n)
    have hsum_d : ∑ j : Fin m, d n j • y j = (N n)⁻¹ • T (z n) := by
      rw [hdecomp (z n), Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [d]; rw [mul_smul]
    rw [sub_zero, hsum_d, _root_.VectorLattice.abs_smul, abs_of_pos (inv_pos.mpr hNpos)]
    have hinv : (N n)⁻¹ ≤ (k : ℝ)⁻¹ := (inv_le_inv₀ hNpos (Nat.cast_pos.mpr hk)).mpr <|
      ((Nat.cast_le.mpr hn).trans (by linarith : (n : ℝ) ≤ n + 1)).trans (hNz n)
    exact (smul_le_smul_of_nonneg_left (hu (T (z n)) ⟨z n, hz n, rfl⟩)
      (inv_nonneg.mpr hNpos.le)).trans (hsmul_mono hinv hu0)

/-- **Coordinate decomposition of finite-rank order-continuous linear operators**: if `X` is a
lattice-ordered real vector space, `Y` is an Archimedean real vector lattice, and `T : X →ₗ[ℝ] Y`
is order continuous with finite-dimensional range, then there exist `m : ℕ`, vectors
`y : Fin m → Y`, and order-continuous linear functionals `f : Fin m → (X →ₗ[ℝ] ℝ)` such that
`T x = ∑ i, f i x • y i` for all `x : X`. -/
theorem exists_fin_decomp_of_isOrderContinuous_range_finite {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    [IsArchimedeanLatticeGroup Y]
    {T : X →ₗ[ℝ] Y} (hT : IsOrderContinuous T) (hfin : Module.Finite ℝ (LinearMap.range T)) :
    ∃ (m : ℕ) (y : Fin m → Y) (f : Fin m → X →ₗ[ℝ] ℝ),
      (∀ i, IsOrderContinuous (f i)) ∧ ∀ x : X, T x = ∑ i, f i x • y i :=
  let ⟨m, y, f, hf, hEq, _⟩ := exists_basis_decomp_aux hT hfin
  ⟨m, y, f, hf, hEq⟩

end FiniteRankDecomposition
end VectorLattice

namespace OrderBoundedLinearMap
open PaperLib.OrderBoundedLinearMap

/-- Bundled `OrderBoundedLinearMap` coordinate decomposition: every finite-rank operator
`T ∈ orderContinuousSubmodule X Y` from a lattice-ordered real vector space `X` into an Archimedean
real vector lattice `Y` decomposes as `T x = ∑ i, f i x • y i` with
`f : Fin m → OrderBoundedLinearMap ℝ X ℝ` satisfying `∀ i, f i ∈ orderContinuousSubmodule X ℝ`. -/
theorem exists_fin_decomp_of_range_finite {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    [IsArchimedeanLatticeGroup Y]
    {T : OrderBoundedLinearMap ℝ X Y} (hT : T ∈ orderContinuousSubmodule X Y)
    (hfin : Module.Finite ℝ (LinearMap.range T.toLinearMap)) :
    ∃ (m : ℕ) (y : Fin m → Y) (f : Fin m → OrderBoundedLinearMap ℝ X ℝ),
      (∀ i, f i ∈ orderContinuousSubmodule X ℝ) ∧ ∀ x : X, T x = ∑ i, f i x • y i := by
  obtain ⟨m, y, fLin, hf_oc, hEq, hf_bdd⟩ :=
    _root_.VectorLattice.exists_basis_decomp_aux (mem_orderContinuousSubmodule_iff.mp hT) hfin
  exact ⟨m, y, fun i ↦ ⟨fLin i, hf_bdd T.isOrderBounded i⟩, fun i ↦ hf_oc i, hEq⟩

/-! #### Non-Vacuity and Separation Witnesses on `ℝ × ℝ` and `Fin 2 → ℝ` -/

section Witnesses

/-- Signed-diagonal operator `(x, y) ↦ (x, -y)` in `OrderBoundedLinearMap ℝ (ℝ × ℝ) (ℝ × ℝ)`. -/
def signedDiagRealProd : OrderBoundedLinearMap ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toLinearMap := LinearMap.prod (LinearMap.fst ℝ ℝ ℝ) (-LinearMap.snd ℝ ℝ ℝ)
  isOrderBounded' := PaperLib.LinearMap.isOrderBounded_iff.mpr fun a b _ ↦
    ⟨⟨(a.1, -b.2), by rintro _ ⟨p, ⟨ha, hb⟩, rfl⟩; exact ⟨ha.1, neg_le_neg hb.2⟩⟩,
     ⟨(b.1, -a.2), by rintro _ ⟨p, ⟨ha, hb⟩, rfl⟩; exact ⟨hb.1, neg_le_neg ha.2⟩⟩⟩

@[simp, grind =] lemma signedDiagRealProd_apply (p : ℝ × ℝ) :
    signedDiagRealProd p = (p.1, -p.2) := rfl

/-- `signedDiagRealProd` belongs to `orderContinuousSubalgebra (ℝ × ℝ)`. -/
theorem mem_orderContinuousSubalgebra_signedDiagRealProd :
    signedDiagRealProd ∈ orderContinuousSubalgebra (ℝ × ℝ) := by
  rw [mem_orderContinuousSubalgebra_iff, VectorLattice.isOrderContinuous_iff]
  intro Γ _ _ _ x a hx
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hx
  refine VectorLattice.orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs; refine ⟨α₀, fun α hα ↦ ⟨(hα₀ α hα).1, ?_⟩⟩
  change |-(x α).2 - -a.2| ≤ s.2
  rw [show -(x α).2 - -a.2 = -((x α).2 - a.2) by ring, abs_neg]; exact (hα₀ α hα).2

/-- Signed-diagonal operator `x ↦ (i ↦ if i = 0 then x 0 else -x 1)` on `Fin 2 → ℝ`. -/
def signedDiagFinTwoReal : OrderBoundedLinearMap ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toLinearMap :=
    { toFun := fun x i ↦ if i = 0 then x 0 else -x 1
      map_add' := fun x y ↦ funext fun i ↦ by
        change (if i = 0 then x 0 + y 0 else -(x 1 + y 1)) =
          (if i = 0 then x 0 else -x 1) + (if i = 0 then y 0 else -y 1)
        split_ifs <;> [rfl; exact neg_add (x 1) (y 1)]
      map_smul' := fun r x ↦ funext fun i ↦ by
        change (if i = 0 then (r • x) 0 else -(r • x) 1) = r * (if i = 0 then x 0 else -x 1)
        split_ifs <;> simp [mul_neg] }
  isOrderBounded' := PaperLib.LinearMap.isOrderBounded_iff.mpr fun a b _ ↦
    ⟨⟨fun i ↦ if i = 0 then a 0 else -b 1, by
        rintro _ ⟨x, ⟨ha, hb⟩, rfl⟩ i; dsimp; split_ifs <;> [exact ha 0; exact neg_le_neg (hb 1)]⟩,
     ⟨fun i ↦ if i = 0 then b 0 else -a 1, by
        rintro _ ⟨x, ⟨ha, hb⟩, rfl⟩ i; dsimp; split_ifs <;> [exact hb 0; exact neg_le_neg (ha 1)]⟩⟩

@[simp, grind =] lemma signedDiagFinTwoReal_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    signedDiagFinTwoReal x i = if i = 0 then x 0 else -x 1 := rfl

/-- The Kantorovich modulus of `signedDiagFinTwoReal` is `1` on `Fin 2 → ℝ`. -/
theorem abs_signedDiagFinTwoReal : |signedDiagFinTwoReal| = 1 := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · refine (isLUB_abs_apply signedDiagFinTwoReal hx).2 ?_
    rintro _ ⟨y, hy, rfl⟩ i; fin_cases i
    · exact hy 0
    · change |-y 1| ≤ x 1; exact (abs_neg (y 1)).trans_le (hy 1)
  · let y : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 else -x 1
    have hy : y ∈ {q : Fin 2 → ℝ | |q| ≤ x} := fun i ↦ by
      fin_cases i
      · exact (abs_of_nonneg (hx 0)).le
      · change |-x 1| ≤ x 1; exact (abs_neg (x 1)).trans_le (abs_of_nonneg (hx 1)).le
    have heval : |signedDiagFinTwoReal y| = x := funext fun i ↦ by
      fin_cases i
      · exact abs_of_nonneg (hx 0)
      · change |- -x 1| = x 1; rw [neg_neg]; exact abs_of_nonneg (hx 1)
    exact heval ▸ (isLUB_abs_apply signedDiagFinTwoReal hx).1 ⟨y, hy, rfl⟩

/-- `signedDiagRealProd` is distinct from `1`. -/
theorem signedDiagRealProd_ne_one : signedDiagRealProd ≠ 1 := fun h ↦ by
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ)))
  simp only [signedDiagRealProd_apply, one_apply] at h1; linarith

/-- `signedDiagRealProd` is an involution (`signedDiagRealProd * signedDiagRealProd = 1`). -/
theorem signedDiagRealProd_mul_self : signedDiagRealProd * signedDiagRealProd = 1 := by
  ext p <;> simp

/-- Strictly upper-triangular positive operator `(x, y) ↦ (y, 0)` on `ℝ × ℝ`. -/
def upperNilpotentRealProd : OrderBoundedLinearMap ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toLinearMap := LinearMap.prod (LinearMap.snd ℝ ℝ ℝ) 0
  isOrderBounded' := LinearMap.IsOrderBounded.of_monotone fun _ _ h ↦ ⟨h.2, le_rfl⟩

@[simp, grind =] lemma upperNilpotentRealProd_apply (p : ℝ × ℝ) :
    upperNilpotentRealProd p = (p.2, 0) := rfl

/-- `upperNilpotentRealProd` is nonnegative (`0 ≤ upperNilpotentRealProd`). -/
theorem upperNilpotentRealProd_nonneg : 0 ≤ upperNilpotentRealProd := fun _ hp ↦ ⟨hp.2, le_rfl⟩

/-- `upperNilpotentRealProd` is nonzero. -/
theorem upperNilpotentRealProd_ne_zero : upperNilpotentRealProd ≠ 0 := fun h ↦ by
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ)))
  simp only [upperNilpotentRealProd_apply, zero_apply, Prod.fst_zero] at h1
  exact one_ne_zero h1

/-- `upperNilpotentRealProd` is nilpotent (`N * N = 0`). -/
theorem upperNilpotentRealProd_mul_self :
    upperNilpotentRealProd * upperNilpotentRealProd = 0 := by ext p <;> simp

/-- Multiplication in `OrderBoundedLinearMap ℝ (ℝ × ℝ) (ℝ × ℝ)` is non-commutative. -/
theorem exists_mul_ne_real_prod :
    ∃ S T : OrderBoundedLinearMap ℝ (ℝ × ℝ) (ℝ × ℝ), S * T ≠ T * S := by
  refine ⟨upperNilpotentRealProd, signedDiagRealProd, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ)))
  simp only [mul_apply, signedDiagRealProd_apply, upperNilpotentRealProd_apply] at h1; linarith

/-- Concrete witness for finite-rank coordinate decomposition on `ℝ × ℝ`. -/
theorem exists_fin_decomp_signedDiagRealProd :
    ∃ (m : ℕ) (y : Fin m → ℝ × ℝ) (f : Fin m → (ℝ × ℝ) →ₗ[ℝ] ℝ),
      (∀ i, VectorLattice.IsOrderContinuous (f i)) ∧
        ∀ x : ℝ × ℝ, signedDiagRealProd.toLinearMap x = ∑ i, f i x • y i := by
  have hsurj : LinearMap.range signedDiagRealProd.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun p ↦ ⟨(p.1, -p.2), by simp [signedDiagRealProd]⟩
  have hfin : Module.Finite ℝ (LinearMap.range signedDiagRealProd.toLinearMap) := by
    rw [hsurj]
    exact Module.Finite.of_basis (((Module.Basis.singleton Unit ℝ).prod
      (Module.Basis.singleton Unit ℝ)).map Submodule.topEquiv.symm)
  exact VectorLattice.exists_fin_decomp_of_isOrderContinuous_range_finite
    (mem_orderContinuousSubalgebra_iff.mp mem_orderContinuousSubalgebra_signedDiagRealProd) hfin

end Witnesses
end OrderBoundedLinearMap
