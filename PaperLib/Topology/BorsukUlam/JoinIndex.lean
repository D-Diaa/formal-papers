module

public import PaperLib.Topology.BorsukUlam.SimplexJoin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Connected.PathConnected

/-!
# Equivariant Topological Index, Coset Retractions, and Integer Translation

For a group `G` acting on a topological space `X`, the equivariant topological index `ind_G(X)` is
the infimum in `ℕ∞` of `n : ℕ` for which there exists a continuous `G`-equivariant map
`X →_G TopJoin.iteratedJoin n G` into the `(n + 1)`-fold iterated join `E_n G`. Building on the
simplex quotient presentation and join concatenation API in
`PaperLib.Topology.BorsukUlam.SimplexJoin`, this module develops `EquivariantMap.topIndex`,
proves monotonicity, fixed-point obstruction, join subadditivity for finite discrete `G` or compact
`G`-spaces, right-coset retractions `E_n G →_H E_n H` for subgroups `H ≤ G`, and the integer
translation collapse `ind_ℤ(ℝ) = ind_ℤ(E_{n+1} ℤ) = 1`. All results are proved under standard Lean
axioms.

## Main declarations

* `EquivariantMap.topIndex`, `EquivariantMap.topIndex_le_natCast_iff`,
  `EquivariantMap.topIndex_eq_zero_iff`, `EquivariantMap.topIndex_iteratedJoin_le`,
  `EquivariantMap.topIndex_le_of_equivariantMap`,
  `EquivariantMap.topIndex_eq_of_equivariantHomeomorph`,
  `EquivariantMap.topIndex_eq_top_of_not_isFixedPointFreeAction`: equivariant topological index
  threshold, monotonicity, homeomorphism invariance, and non-free obstruction.
* `EquivariantMap.topIndex_topJoin_le`, `EquivariantMap.topIndex_topJoin_le_of_compact`: join
  subadditivity `ind_G(X * Y) ≤ ind_G(X) + ind_G(Y) + 1` for finite discrete `G` or compact `X, Y`.
* `EquivariantMap.discreteSubgroupIncl`, `EquivariantMap.discreteSubgroupRetract`,
  `EquivariantMap.nonempty_equivariantMap_iteratedJoin_subgroup`: canonical `H`-equivariant
  inclusion and right-coset retraction between `E_n H` and `E_n G`.
* `TopJoin.intShiftMulActionReal`, `TopJoin.realToJoinMultiplicativeInt`,
  `TopJoin.iteratedJoinToRealMultiplicativeInt`, `TopJoin.topIndex_real_multiplicative_int`,
  `TopJoin.topIndex_iteratedJoin_multiplicative_int`: integer translation action and topological
  index collapse `ind_ℤ(ℝ) = ind_ℤ(E_{n+1} ℤ) = 1`.
-/

public section

open scoped unitInterval
open Convexity

universe u v

/-! ### Equivariant topological index and subgroup coset retractions -/

namespace EquivariantMap

/-- The `ℕ∞`-valued equivariant topological index `ind_G(X)`, defined as the infimum of `n : ℕ`
for which there exists a continuous `G`-equivariant map `X →_G TopJoin.iteratedJoin n G` (and `⊤`
when no such map exists). -/
noncomputable def topIndex (G : Type*) (X : Type*) [TopologicalSpace G] [TopologicalSpace X]
    [SMul G G] [SMul G X] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (EquivariantMap G X (TopJoin.iteratedJoin n G))), (n : ℕ∞)

theorem topIndex_def (G : Type*) (X : Type*) [TopologicalSpace G] [TopologicalSpace X]
    [SMul G G] [SMul G X] :
    topIndex G X =
      ⨅ (n : ℕ) (_ : Nonempty (EquivariantMap G X (TopJoin.iteratedJoin n G))), (n : ℕ∞) := by
  simp only [topIndex]

/-- Threshold characterization `ind_G(X) ≤ n ↔ Nonempty (EquivariantMap G X (E_n G))`. -/
@[simp]
theorem topIndex_le_natCast_iff {G : Type*} {X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [SMul G G] [SMul G X] (n : ℕ) :
    topIndex G X ≤ (n : ℕ∞) ↔ Nonempty (EquivariantMap G X (TopJoin.iteratedJoin n G)) := by
  refine ⟨fun hle ↦ ?_, fun hne ↦ by rw [topIndex_def]; exact iInf₂_le n hne⟩
  have hlt : topIndex G X < ((n + 1 : ℕ) : ℕ∞) :=
    hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  rw [topIndex_def, iInf_lt_iff] at hlt
  obtain ⟨k, hk⟩ := hlt
  rw [iInf_lt_iff] at hk
  obtain ⟨⟨f⟩, hkn⟩ := hk
  have hle_kn : k ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkn)
  exact ⟨(TopJoin.iteratedInlStep hle_kn).comp f⟩

/-- Zero-index characterization `ind_G(X) = 0 ↔ Nonempty (EquivariantMap G X G)`. -/
@[simp]
theorem topIndex_eq_zero_iff {G : Type*} {X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [SMul G G] [SMul G X] :
    topIndex G X = 0 ↔ Nonempty (EquivariantMap G X G) := by
  rw [← nonpos_iff_eq_zero]
  exact topIndex_le_natCast_iff 0

/-- Trivial upper bound `ind_G(E_n G) ≤ n` via the identity `G`-map. -/
theorem topIndex_iteratedJoin_le (G : Type*) [TopologicalSpace G] [SMul G G] (n : ℕ) :
    topIndex G (TopJoin.iteratedJoin n G) ≤ (n : ℕ∞) :=
  (topIndex_le_natCast_iff n).mpr ⟨EquivariantMap.id G _⟩

/-- Monotonicity of `EquivariantMap.topIndex` along `f : EquivariantMap G X Y`. -/
theorem topIndex_le_of_equivariantMap {G : Type*} {X Y : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G G] [SMul G X] [SMul G Y]
    (f : EquivariantMap G X Y) : topIndex G X ≤ topIndex G Y := by
  rw [topIndex_def]
  exact le_iInf₂ fun n ⟨g⟩ ↦ (topIndex_le_natCast_iff n).mpr ⟨g.comp f⟩

/-- Invariance of `EquivariantMap.topIndex` under `G`-equivariant homeomorphisms. -/
theorem topIndex_eq_of_equivariantHomeomorph {G : Type*} {X Y : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G G] [SMul G X] [SMul G Y]
    (e : EquivariantHomeomorph G X Y) : topIndex G X = topIndex G Y :=
  le_antisymm (topIndex_le_of_equivariantMap e.toEquivariantMap)
    (topIndex_le_of_equivariantMap e.symm.toEquivariantMap)

private lemma smul_iteratedJoin_eq_mulAction {G : Type*} [Monoid G] {A : Type u} [MulAction G A]
    (n : ℕ) (g : G) (z : TopJoin.iteratedJoin n A) :
    @SMul.smul G _ (TopJoin.instSMulIteratedJoinWith n A A) g z =
      @SMul.smul G _ (TopJoin.instMulActionIteratedJoinWith n A A).toSMul g z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      induction z using TopJoin.ind with
      | hinl x => exact congrArg TopJoin.inl (ih x)
      | hinr _ => rfl
      | hseg t x y => exact congrArg (fun x' ↦ TopJoin.seg t x' (g • y)) (ih x)

/-- If `G` is nontrivial and does not act fixed-point-freely on `X`, then `ind_G(X) = ⊤`. -/
theorem topIndex_eq_top_of_not_isFixedPointFreeAction {G : Type*} {X : Type*} [Group G]
    [Nontrivial G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
    (h : ¬ IsFixedPointFreeAction G X) : topIndex G X = ⊤ := by
  rw [eq_top_iff, topIndex_def]
  refine le_iInf₂ fun n ⟨f⟩ ↦ False.elim (h ?_)
  have hf_smul : ∀ (g : G) (x : X),
      f (g • x) =
        @SMul.smul G _ (TopJoin.instMulActionIteratedJoinWith n G G).toSMul g (f x) :=
    fun g x ↦ (f.map_smul g x).trans (smul_iteratedJoin_eq_mulAction n g (f x))
  exact ((TopJoin.isFreeAction_iteratedJoin (isFreeAction_self G) n).isFixedPointFreeAction
    |>.of_map_smul hf_smul)

/-- Join subadditivity `ind_G(X * Y) ≤ ind_G(X) + ind_G(Y) + 1` for a finite discrete group `G`. -/
theorem topIndex_topJoin_le {G X Y : Type u} [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] [SMul G G] [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] :
    topIndex G (TopJoin X Y) ≤ topIndex G X + topIndex G Y + 1 := by
  rcases eq_top_or_lt_top (topIndex G X) with hX | hX
  · simp [hX]
  rcases eq_top_or_lt_top (topIndex G Y) with hY | hY
  · simp [hY]
  lift topIndex G X to ℕ using hX.ne with m hm
  lift topIndex G Y to ℕ using hY.ne with n hn
  obtain ⟨f⟩ := (topIndex_le_natCast_iff m).mp hm.symm.le
  obtain ⟨g⟩ := (topIndex_le_natCast_iff n).mp hn.symm.le
  have hcast : (m : ℕ∞) + (n : ℕ∞) + 1 = ((m + n + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast, topIndex_le_natCast_iff]
  exact ⟨(TopJoin.joinIteratedEquivariantHomeomorph G G m n).toEquivariantMap.comp
    (TopJoin.equivariantMap f g)⟩

/-- Join subadditivity `ind_G(X * Y) ≤ ind_G(X) + ind_G(Y) + 1` for arbitrary discrete `G` and
compact `G`-spaces `X` and `Y`. -/
theorem topIndex_topJoin_le_of_compact {G : Type v} {X Y : Type u} [TopologicalSpace G]
    [DiscreteTopology G] [Nonempty G] [SMul G G] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [SMul G X] [SMul G Y] :
    topIndex G (TopJoin X Y) ≤ topIndex G X + topIndex G Y + 1 := by
  rcases eq_top_or_lt_top (topIndex G X) with hX | hX
  · simp [hX]
  rcases eq_top_or_lt_top (topIndex G Y) with hY | hY
  · simp [hY]
  lift topIndex G X to ℕ using hX.ne with m hm
  lift topIndex G Y to ℕ using hY.ne with n hn
  obtain ⟨f⟩ := (topIndex_le_natCast_iff m).mp hm.symm.le
  obtain ⟨g⟩ := (topIndex_le_natCast_iff n).mp hn.symm.le
  have hcast : (m : ℕ∞) + (n : ℕ∞) + 1 = ((m + n + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast, topIndex_le_natCast_iff]
  refine ⟨TopJoin.equivariantDesc
    ((TopJoin.joinInlEquivariant G G m n).comp f)
    ((TopJoin.joinInrEquivariant G G m n).comp g)
    ⟨fun p ↦ TopJoin.joinSeg m n p.1 (f p.2.1) (g p.2.2),
      TopJoin.continuous_joinIterated_seg_of_compact m n f.toContinuousMap g.toContinuousMap⟩
    (fun x y ↦ TopJoin.joinSeg_zero_eq_joinInlEquivariant G m n (f x) (g y))
    (fun x y ↦ TopJoin.joinSeg_one_eq_joinInrEquivariant G m n (f x) (g y))
    (fun h t x y ↦ by
      change TopJoin.joinSeg m n t (f (h • x)) (g (h • y)) =
        h • TopJoin.joinSeg m n t (f x) (g y)
      rw [f.map_smul, g.map_smul, TopJoin.joinSeg_smul])⟩

private def liftIteratedJoinEquivariant {H : Type*} {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [SMul H A] [SMul H B] (f₀ : EquivariantMap H A B) :
    (n : ℕ) → EquivariantMap H (TopJoin.iteratedJoin n A) (TopJoin.iteratedJoin n B)
  | 0 => f₀
  | n + 1 => TopJoin.equivariantMap (liftIteratedJoinEquivariant f₀ n) f₀

/-- Canonical `H`-equivariant inclusion `E_n H →_H E_n G` for a subgroup `H : Subgroup G`. -/
def discreteSubgroupIncl (G : Type u) [Group G] [TopologicalSpace G]
    (H : Subgroup G) (n : ℕ) :
    EquivariantMap H (TopJoin.iteratedJoin n H) (TopJoin.iteratedJoin n G) :=
  liftIteratedJoinEquivariant
    { toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
      map_smul' := fun _ _ ↦ rfl }
    n

/-- Right-coset `H`-equivariant retraction `E_n G →_H E_n H` for a subgroup `H : Subgroup G` of a
discrete group `G`. -/
noncomputable def discreteSubgroupRetract (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) (n : ℕ) :
    EquivariantMap H (TopJoin.iteratedJoin n G) (TopJoin.iteratedJoin n H) := by
  classical
  let rel : Setoid G :=
    { r := fun x y ↦ ∃ h : H, (h : G) * x = y
      iseqv :=
        { refl := fun x ↦ ⟨1, one_mul x⟩
          symm := fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [← hh, Subgroup.coe_inv, inv_mul_cancel_left]⟩
          trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦
            ⟨h₂ * h₁, by rw [Subgroup.coe_mul, mul_assoc, hh₁, hh₂]⟩ } }
  let rep : Quotient rel → G := Quotient.out
  have hrel_self : ∀ g : G, rel (rep (Quotient.mk rel g)) g :=
    fun g ↦ Quotient.exact (Quotient.out_eq' (Quotient.mk rel g))
  let r₀Fun : G → H := fun g ↦ ⟨g * (rep (Quotient.mk rel g))⁻¹, by
    obtain ⟨h, hh⟩ := hrel_self g
    have hg : g * (rep (Quotient.mk rel g))⁻¹ = (h : G) :=
      calc g * (rep (Quotient.mk rel g))⁻¹
          = ((h : G) * rep (Quotient.mk rel g)) * (rep (Quotient.mk rel g))⁻¹ := by
            nth_rw 1 [← hh]
        _ = (h : G) := mul_inv_cancel_right _ _
    rw [hg]
    exact h.2⟩
  have hr₀_smul : ∀ (h : H) (g : G), r₀Fun ((h : G) * g) = h * r₀Fun g := by
    intro h g
    have hq : Quotient.mk rel ((h : G) * g) = Quotient.mk rel g :=
      Quotient.sound ⟨h⁻¹, by simp⟩
    ext
    simp [r₀Fun, hq, mul_assoc]
  exact liftIteratedJoinEquivariant
    { toContinuousMap := ⟨r₀Fun, continuous_of_discreteTopology⟩
      map_smul' := hr₀_smul }
    n

private lemma hSubgroup_smul_iteratedJoin {G : Type u} [Group G] (H : Subgroup G)
    (n : ℕ) (h : H) (z : TopJoin.iteratedJoin n G) :
    @SMul.smul H _ (TopJoin.instSMulIteratedJoinWith n G G) h z =
      @SMul.smul G _ (TopJoin.instSMulIteratedJoinWith n G G) (h : G) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      induction z using TopJoin.ind with
      | hinl x => exact congrArg TopJoin.inl (ih x)
      | hinr _ => rfl
      | hseg t x y => exact congrArg (fun x' ↦ TopJoin.seg t x' ((h : G) • y)) (ih x)

/-- Any continuous `G`-equivariant map `E_n G →_G E_m G` on a discrete group `G` restricts via
right-coset retraction to a continuous `H`-equivariant map `E_n H →_H E_m H`. -/
theorem nonempty_equivariantMap_iteratedJoin_subgroup {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) {n m : ℕ}
    (h : Nonempty (EquivariantMap G (TopJoin.iteratedJoin n G) (TopJoin.iteratedJoin m G))) :
    Nonempty (EquivariantMap H (TopJoin.iteratedJoin n H) (TopJoin.iteratedJoin m H)) := by
  obtain ⟨f⟩ := h
  let fH : EquivariantMap H (TopJoin.iteratedJoin n G) (TopJoin.iteratedJoin m G) :=
    { toContinuousMap := f.toContinuousMap
      map_smul' := fun k z ↦
        ((congrArg f (hSubgroup_smul_iteratedJoin H n k z)).trans (f.map_smul (k : G) z)).trans
          (hSubgroup_smul_iteratedJoin H m k (f z)).symm }
  exact ⟨(discreteSubgroupRetract G H m).comp (fH.comp (discreteSubgroupIncl G H n))⟩

end EquivariantMap

/-! ### Integer translation model `ind_ℤ(ℝ) = ind_ℤ(E_{n+1} ℤ) = 1` -/

namespace TopJoin

/-- Action of `Multiplicative ℤ` on `ℝ` by integer translation `m • x = toAdd m + x`. -/
@[instance_reducible]
def intShiftMulActionReal : MulAction (Multiplicative ℤ) ℝ where
  smul m x := ((Multiplicative.toAdd m : ℤ) : ℝ) + x
  one_smul x := by
    change ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x = x
    simp
  mul_smul m₁ m₂ x := by
    change ((Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂ : ℤ) : ℝ) + x =
      ((Multiplicative.toAdd m₁ : ℤ) : ℝ) + (((Multiplicative.toAdd m₂ : ℤ) : ℝ) + x)
    push_cast
    ring

private noncomputable def realToJoinFun (x : ℝ) :
    TopJoin (Multiplicative ℤ) (Multiplicative ℤ) :=
  let k : ℤ := ⌊x⌋
  let y : ℝ := x - k
  if hy : y ≤ 1 / 2 then
    seg ⟨2 * y, by linarith [Int.floor_le x], by linarith⟩
      (Multiplicative.ofAdd k) (Multiplicative.ofAdd k)
  else
    seg ⟨2 - 2 * y, by linarith [Int.lt_floor_add_one x], by linarith⟩
      (Multiplicative.ofAdd (k + 1)) (Multiplicative.ofAdd k)

private lemma continuousOn_realToJoinFun_Icc (k : ℤ) :
    ContinuousOn realToJoinFun (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  have h1 : ContinuousOn realToJoinFun (Set.Icc (k : ℝ) ((k : ℝ) + 1 / 2)) := by
    let tL : Set.Icc (k : ℝ) ((k : ℝ) + 1 / 2) → unitInterval :=
      fun x ↦ ⟨2 * ((x : ℝ) - k), by linarith [x.2.1], by linarith [x.2.2]⟩
    have htL : Continuous tL := Continuous.subtype_mk
      ((continuous_const (y := (2 : ℝ))).mul
        (continuous_subtype_val.sub (continuous_const (y := (k : ℝ))))) _
    let fL : Set.Icc (k : ℝ) ((k : ℝ) + 1 / 2) →
        TopJoin (Multiplicative ℤ) (Multiplicative ℤ) :=
      fun x ↦ seg (tL x) (Multiplicative.ofAdd k) (Multiplicative.ofAdd k)
    have hfL : Continuous fL :=
      continuous_seg.comp (htL.prodMk (continuous_const.prodMk continuous_const))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hfL.congr fun x ↦ ?_
    have hfl : ⌊(x : ℝ)⌋ = k :=
      Int.floor_eq_iff.mpr ⟨x.2.1, by linarith [x.2.2]⟩
    have hy : (x : ℝ) - (k : ℝ) ≤ 1 / 2 := by linarith [x.2.2]
    change fL x = realToJoinFun (x : ℝ)
    dsimp only [fL, tL, realToJoinFun]
    simp only [hfl]
    split_ifs with hle
    · rfl
    · exact False.elim (hle hy)
  have h2 : ContinuousOn realToJoinFun (Set.Icc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1)) := by
    let tR : Set.Icc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) → unitInterval :=
      fun x ↦ ⟨2 - 2 * ((x : ℝ) - k), by linarith [x.2.2], by linarith [x.2.1]⟩
    have htR : Continuous tR := Continuous.subtype_mk
      ((continuous_const (y := (2 : ℝ))).sub ((continuous_const (y := (2 : ℝ))).mul
        (continuous_subtype_val.sub (continuous_const (y := (k : ℝ)))))) _
    let fR : Set.Icc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) →
        TopJoin (Multiplicative ℤ) (Multiplicative ℤ) :=
      fun x ↦ seg (tR x) (Multiplicative.ofAdd (k + 1)) (Multiplicative.ofAdd k)
    have hfR : Continuous fR :=
      continuous_seg.comp (htR.prodMk (continuous_const.prodMk continuous_const))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hfR.congr fun x ↦ ?_
    change fR x = realToJoinFun (x : ℝ)
    by_cases hx1 : (x : ℝ) = (k : ℝ) + 1
    · have hfl : ⌊(x : ℝ)⌋ = k + 1 := by
        rw [hx1]; exact_mod_cast Int.floor_intCast (k + 1)
      have hy : (x : ℝ) - ((k + 1 : ℤ) : ℝ) ≤ 1 / 2 := by rw [hx1]; push_cast; norm_num
      have h0_R : tR x = 0 := by ext; simp [tR, hx1]
      have h0_L : (⟨2 * ((x : ℝ) - ((k + 1 : ℤ) : ℝ)), by push_cast [hx1]; norm_num,
          by push_cast [hx1]; norm_num⟩ : unitInterval) = 0 := by ext; push_cast [hx1]; ring
      dsimp only [fR, realToJoinFun]
      simp only [hfl, h0_R]
      split_ifs with hle
      · rw [h0_L, seg_zero, seg_zero]
      · exact False.elim (hle hy)
    · have hlt : (x : ℝ) < (k : ℝ) + 1 := lt_of_le_of_ne x.2.2 hx1
      have hfl : ⌊(x : ℝ)⌋ = k :=
        Int.floor_eq_iff.mpr ⟨by linarith [x.2.1], hlt⟩
      by_cases hx_half : (x : ℝ) = (k : ℝ) + 1 / 2
      · have hy : (x : ℝ) - (k : ℝ) ≤ 1 / 2 := by linarith
        have h1_R : tR x = 1 := by ext; dsimp [tR]; rw [hx_half]; ring
        have h1_L : (⟨2 * ((x : ℝ) - k), by linarith [x.2.1], by linarith⟩ :
            unitInterval) = 1 := by ext; dsimp; rw [hx_half]; ring
        dsimp only [fR, realToJoinFun]
        simp only [hfl, h1_R]
        split_ifs with hle
        · rw [h1_L, seg_one, seg_one]
        · exact False.elim (hle hy)
      · have hy : ¬ (x : ℝ) - (k : ℝ) ≤ 1 / 2 := by
          have hgt : (k : ℝ) + 1 / 2 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx_half)
          linarith
        dsimp only [fR, tR, realToJoinFun]
        simp only [hfl]
        split_ifs with hle
        · exact False.elim (hy hle)
        · rfl
  have hunion : Set.Icc (k : ℝ) ((k : ℝ) + 1) =
      Set.Icc (k : ℝ) ((k : ℝ) + 1 / 2) ∪ Set.Icc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) := by
    ext x; simp only [Set.mem_Icc, Set.mem_union]
    exact ⟨fun ⟨h0, h1⟩ ↦ le_total x (k + 1 / 2) |>.imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩),
      by rintro (⟨h0, h⟩ | ⟨h, h1⟩) <;> constructor <;> linarith⟩
  rw [hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- Explicit continuous `ℤ`-equivariant map `ℝ →_ℤ (ℤ * ℤ)` under integer translation. -/
noncomputable def realToJoinMultiplicativeInt :
    let _ := intShiftMulActionReal
    EquivariantMap (Multiplicative ℤ) ℝ (iteratedJoin 1 (Multiplicative ℤ)) :=
  let _ := intShiftMulActionReal
  { toContinuousMap :=
      ⟨realToJoinFun, continuous_iff_continuousAt.mpr fun x ↦ by
        let k := ⌊x⌋
        have hOn : ContinuousOn realToJoinFun (Set.Icc ((k - 1 : ℤ) : ℝ) ((k : ℝ) + 1)) := by
          have hunion : Set.Icc ((k - 1 : ℤ) : ℝ) ((k : ℝ) + 1) =
              Set.Icc ((k - 1 : ℤ) : ℝ) (((k - 1 : ℤ) : ℝ) + 1) ∪
                Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
            ext z; push_cast; simp only [Set.mem_Icc, Set.mem_union]
            exact ⟨fun ⟨h0, h1⟩ ↦ le_total z k |>.imp (fun h ↦ ⟨h0, by linarith⟩)
              (fun h ↦ ⟨h, h1⟩),
              by rintro (⟨h0, h⟩ | ⟨h, h1⟩) <;> constructor <;> linarith⟩
          rw [hunion]
          exact (continuousOn_realToJoinFun_Icc (k - 1)).union_of_isClosed
            (continuousOn_realToJoinFun_Icc k) isClosed_Icc isClosed_Icc
        exact hOn.continuousAt (Icc_mem_nhds
          (by push_cast; linarith [Int.floor_le x]) (Int.lt_floor_add_one x))⟩
    map_smul' := fun m x ↦ by
      let z : ℤ := Multiplicative.toAdd m
      have hfl : ⌊(z : ℝ) + x⌋ = z + ⌊x⌋ := by simp [add_comm]
      have hdiff : ((z : ℝ) + x) - ((z + ⌊x⌋ : ℤ) : ℝ) = x - (⌊x⌋ : ℝ) := by push_cast; ring
      have hm1 : Multiplicative.ofAdd (z + ⌊x⌋) = m * Multiplicative.ofAdd ⌊x⌋ := by
        rw [ofAdd_add, ofAdd_toAdd]
      have hm2 : Multiplicative.ofAdd (z + ⌊x⌋ + 1) = m * Multiplicative.ofAdd (⌊x⌋ + 1) := by
        rw [add_assoc, ofAdd_add, ofAdd_toAdd]
      change realToJoinFun ((z : ℝ) + x) = m • realToJoinFun x
      dsimp only [realToJoinFun]
      simp only [hfl, hdiff]
      split_ifs
      · change seg _ _ _ = seg _ (m * _) (m * _)
        rw [hm1]
      · change seg _ _ _ = seg _ (m * _) (m * _)
        rw [hm2, hm1] }

/-- Continuous `ℤ`-equivariant affine projection `E_n ℤ →_ℤ ℝ` sending `q_n(w, m)` to
`∑ j, w_j m_j`. -/
noncomputable def iteratedJoinToRealMultiplicativeInt (n : ℕ) :
    let _ := intShiftMulActionReal
    EquivariantMap (Multiplicative ℤ) (iteratedJoin n (Multiplicative ℤ)) ℝ :=
  let _ := intShiftMulActionReal
  let raw : StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → Multiplicative ℤ) → ℝ :=
    fun p ↦ ∑ j : Fin (n + 1), p.1.weights j * ((Multiplicative.toAdd (p.2 j) : ℤ) : ℝ)
  have hraw_cont : Continuous raw :=
    continuous_finsetSum _ fun j _ ↦ by
      have hCoord : Continuous (fun a : Fin (n + 1) → Multiplicative ℤ ↦
          ((Multiplicative.toAdd (a j) : ℤ) : ℝ)) := continuous_of_discreteTopology
      exact ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_fst).mul
        (hCoord.comp continuous_snd)
  have hraw_eq : ∀ w w' a a',
      simplexQuot n (Multiplicative ℤ) (w, a) = simplexQuot n (Multiplicative ℤ) (w', a') →
      raw (w, a) = raw (w', a') := by
    intro w w' a a' h
    obtain ⟨rfl, ha⟩ := (simplexQuot_eq_iff n w w' a a').mp h
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    by_cases hj : 0 < w.weights j
    · rw [ha j hj]
    · have hj0 : w.weights j = 0 := le_antisymm (not_lt.mp hj) (w.weights_nonneg j)
      simp [hj0]
  { toContinuousMap :=
      ⟨fun z ↦
          let p := Classical.choose (surjective_simplexQuot n (Multiplicative ℤ) z)
          raw p,
        (isQuotientMap_simplexQuot n (Multiplicative ℤ)).continuous_iff.mpr <| by
          refine hraw_cont.congr fun ⟨w, a⟩ ↦ ?_
          exact (hraw_eq _ w _ a
            (Classical.choose_spec (surjective_simplexQuot n (Multiplicative ℤ)
              (simplexQuot n (Multiplicative ℤ) (w, a))))).symm⟩
    map_smul' := fun m z ↦ by
      obtain ⟨⟨w, a⟩, rfl⟩ := surjective_simplexQuot n (Multiplicative ℤ) z
      rw [← simplexQuot_smul]
      have hL : raw (Classical.choose (surjective_simplexQuot n (Multiplicative ℤ)
          (simplexQuot n (Multiplicative ℤ) (w, fun i ↦ m • a i)))) =
          raw (w, fun i ↦ m • a i) :=
        hraw_eq _ w _ _ (Classical.choose_spec (surjective_simplexQuot n (Multiplicative ℤ) _))
      have hR : raw (Classical.choose (surjective_simplexQuot n (Multiplicative ℤ)
          (simplexQuot n (Multiplicative ℤ) (w, a)))) = raw (w, a) :=
        hraw_eq _ w _ _ (Classical.choose_spec (surjective_simplexQuot n (Multiplicative ℤ) _))
      change raw _ = ((Multiplicative.toAdd m : ℤ) : ℝ) + raw _
      rw [hL, hR]
      dsimp only [raw]
      have hsum : ∑ j : Fin (n + 1), w.weights j = 1 := by
        have h := w.total
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
      calc ∑ j : Fin (n + 1), w.weights j * ((Multiplicative.toAdd (m * a j) : ℤ) : ℝ)
          = ∑ j : Fin (n + 1), (w.weights j * ((Multiplicative.toAdd m : ℤ) : ℝ) +
              w.weights j * ((Multiplicative.toAdd (a j) : ℤ) : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [toAdd_mul]; push_cast; ring
        _ = (∑ j : Fin (n + 1), w.weights j) * ((Multiplicative.toAdd m : ℤ) : ℝ) +
              ∑ j : Fin (n + 1), w.weights j * ((Multiplicative.toAdd (a j) : ℤ) : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ((Multiplicative.toAdd m : ℤ) : ℝ) +
              ∑ j : Fin (n + 1), w.weights j * ((Multiplicative.toAdd (a j) : ℤ) : ℝ) := by
            rw [hsum, one_mul] }

/-- Under integer translation on `ℝ`, `ind_ℤ(ℝ) = 1`. -/
theorem topIndex_real_multiplicative_int :
    let _ := intShiftMulActionReal
    EquivariantMap.topIndex (Multiplicative ℤ) ℝ = 1 := by
  let _ := intShiftMulActionReal
  refine le_antisymm ?_ ?_
  · exact (EquivariantMap.topIndex_le_natCast_iff 1).mpr ⟨realToJoinMultiplicativeInt⟩
  · by_contra! hlt
    have h0 : EquivariantMap.topIndex (Multiplicative ℤ) ℝ ≤ (0 : ℕ∞) :=
      (Order.lt_one_iff.mp hlt).le
    obtain ⟨g⟩ := (EquivariantMap.topIndex_le_natCast_iff 0).mp h0
    have hconst : g ((Multiplicative.ofAdd 1 : Multiplicative ℤ) • (0 : ℝ)) = g 0 :=
      isPreconnected_univ.constant (Y := Multiplicative ℤ) g.continuous.continuousOn trivial trivial
    rw [g.map_smul] at hconst
    have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 := isFreeAction_self _ hconst
    exact absurd (congrArg Multiplicative.toAdd h1) one_ne_zero

/-- For every `n : ℕ`, `ind_ℤ(E_{n+1} ℤ) = 1`. -/
theorem topIndex_iteratedJoin_multiplicative_int (n : ℕ) :
    EquivariantMap.topIndex (Multiplicative ℤ) (iteratedJoin (n + 1) (Multiplicative ℤ)) = 1 := by
  let _ := intShiftMulActionReal
  refine le_antisymm ?_ ?_
  · exact (EquivariantMap.topIndex_le_natCast_iff 1).mpr
      ⟨realToJoinMultiplicativeInt.comp (iteratedJoinToRealMultiplicativeInt (n + 1))⟩
  · by_contra! hlt
    have h0 : EquivariantMap.topIndex (Multiplicative ℤ)
        (iteratedJoin (n + 1) (Multiplicative ℤ)) ≤ (0 : ℕ∞) :=
      (Order.lt_one_iff.mp hlt).le
    obtain ⟨g⟩ := (EquivariantMap.topIndex_le_natCast_iff 0).mp h0
    have hstep : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    let g₁ : EquivariantMap (Multiplicative ℤ) (iteratedJoin 1 (Multiplicative ℤ))
        (Multiplicative ℤ) := g.comp (iteratedInlStep hstep)
    let m₀ : Multiplicative ℤ := Multiplicative.ofAdd 0
    let m₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let x₀ : iteratedJoin 0 (Multiplicative ℤ) := m₀
    let x₁ : iteratedJoin 0 (Multiplicative ℤ) := m₁
    have hp1 : g₁ (seg 0 x₀ m₀) = g₁ (seg 1 x₀ m₀) := by
      have hc : Continuous (fun t : unitInterval ↦ g₁ (seg t x₀ m₀)) :=
        g₁.continuous.comp (continuous_seg.comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
      exact isPreconnected_univ.constant hc.continuousOn trivial trivial
    have hp2 : g₁ (seg 0 x₁ m₀) = g₁ (seg 1 x₁ m₀) := by
      have hc : Continuous (fun t : unitInterval ↦ g₁ (seg t x₁ m₀)) :=
        g₁.continuous.comp (continuous_seg.comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
      exact isPreconnected_univ.constant hc.continuousOn trivial trivial
    have hp1' : g₁ (inl x₀) = g₁ (inr m₀) :=
      (congrArg g₁ (seg_zero x₀ m₀)).symm.trans (hp1.trans (congrArg g₁ (seg_one x₀ m₀)))
    have hp2' : g₁ (inl x₁) = g₁ (inr m₀) :=
      (congrArg g₁ (seg_zero x₁ m₀)).symm.trans (hp2.trans (congrArg g₁ (seg_one x₁ m₀)))
    have hm_mul : m₁ * m₀ = m₁ := by simp [m₀, m₁]
    have hm : m₁ • (inl x₀ : iteratedJoin 1 (Multiplicative ℤ)) = inl x₁ :=
      congrArg inl hm_mul
    have heq : m₁ • g₁ (inl x₀) = g₁ (inl x₀) :=
      (g₁.map_smul m₁ (inl x₀)).symm.trans ((congrArg g₁ hm).trans (hp2'.trans hp1'.symm))
    have h1 : m₁ = 1 := isFreeAction_self _ heq
    exact absurd (congrArg Multiplicative.toAdd h1) one_ne_zero

end TopJoin
