module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFAlgebra.K0Continuity
public import PaperLib.Analysis.OperatorAlgebraClassification.AFAlgebra.MultiMatrixHom

/-!
# Elliott's 1976 Classification Theorem for Bratteli AF $C^*$-Algebras

Establishes Elliott's complete unital and stable classification theorems for concrete Bratteli
approximately finite-dimensional (AF) $C^*$-algebras `CStarAlgebra.BratteliAFAlgebra B` in Lean with
standard axioms
:

1. **Finite-stage $K_0$-lifting and eventual unitary conjugacy**: lifts any ordered group
   homomorphism $\alpha : \mathbb{Z}^r \to_{+o} G_B$ to a finite stage of `B` (preserving the
   order unit in the unital case, or dominated by a matrix amplification $l \cdot d_{B, n}$ in the
   stabilized case) and promotes agreement on $G_B$ to exact unitary conjugacy at a later stage via
   the finite-dimensional Bratteli–Elliott lemma.
2. **Exact Bratteli–Elliott intertwining & Unital Classification (Elliott 1976)**: every
   order-unit-preserving ordered group isomorphism $\varphi : (G_{B_1}, u_{B_1}) \simeq_{+o}
   (G_{B_2}, u_{B_2})$ lifts to a unital $*$-isomorphism
   `e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂` inducing $\varphi$ on $K_0$.
3. **Stable Classification (Elliott 1976)**: every (unscaled) ordered group isomorphism
   $\varphi : G_{B_1} \simeq_{+o} G_{B_2}$ lifts to a non-unital $*$-isomorphism
   `CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ] CompactStabilization (BratteliAFAlgebra B₂)`
   inducing $\varphi$ on stabilized $K_0$.
4. **Concrete `[Nontrivial]` witnesses**:
   - Positive unital isomorphism between diagrams of different stage ranks
     (`Order.stationaryAllOnesBratteli` vs `carTwoBratteli`).
   - Stable-without-unital separation (`triadicBratteli 1` vs `triadicBratteli 2`: stably
     isomorphic yet not unitally isomorphic).
   - Negative stable separation (`Order.stationaryAllOnesBratteli` vs
     `Order.decoupledDyadicBratteli`: not even stably isomorphic by order-unit simplicity).

## Main declarations

- **Finite-stage lifting & eventual unitary conjugacy**: `exists_stage_orderHom_lift`,
  `exists_stage_orderHom_lift_unital`, `exists_stage_orderHom_lift_stabilized`,
  `exists_stage_simplicialTransMap_eq`, `exists_stage_unitary_conj_of_dimensionGroup_eq`,
  `exists_stabilizedStage_unitary_conj_of_dimensionGroup_eq`.
- **Unital Elliott classification**: `exists_starAlgEquiv_of_dimensionGroupIso`,
  `nonempty_starAlgEquiv_bratteliAF_iff`, `nonempty_starAlgEquiv_bratteliAF_iff_orderedK0`.
- **Stable Elliott classification**: `exists_stabilizedEquiv_of_dimensionGroupIso`,
  `nonempty_stabilizedEquiv_bratteliAF_iff`, `nonempty_stabilizedEquiv_bratteliAF_iff_orderedK0`.
- **Concrete `[Nontrivial]` witnesses**: `carTwoBratteli`, `triadicBratteli`,
  `nonempty_starAlgEquiv_stationaryAllOnes_carTwo`, `triadic_stable_not_unital_witness`,
  `isEmpty_stabilizedEquiv_stationaryAllOnes_decoupledDyadic`,
  `isEmpty_starAlgEquiv_stationaryAllOnes_decoupledDyadic`.
-/

public section
noncomputable section

open scoped ComplexOrder
open Order (WithCone)
open StarProjection (OrderedK0 k0Unit)
open CStarMatrix (MultiMatrixCStar orderedK0MultiMatrixIsoPi)

namespace CStarAlgebra

/-! ### Section 1: Finite-Stage $K_0$-Lifting and Eventual Unitary Conjugacy -/

section StageLifting

private def orderIsoToHom {G₁ G₂ : Type*} [AddCommGroup G₁] [PartialOrder G₁]
    [AddCommGroup G₂] [PartialOrder G₂] (φ : G₁ ≃+o G₂) : G₁ →+o G₂ where
  toAddMonoidHom := φ.toAddEquiv.toAddMonoidHom
  monotone' _ _ h := (OrderIsoClass.map_le_map_iff φ).mpr h

private lemma stageOrderHom_transMap (B : Order.BratteliDiagram) {m n : ℕ} (hmn : m ≤ n)
    (x : Fin (B.rank m) → ℤ) :
    B.stageOrderHom n (Order.simplicialTransMap B.rank B.intMult m n hmn x) =
      B.stageOrderHom m x :=
  (WithCone.ofCone B.limitCone).injective <| by
    rw [Order.ofCone_simplicialOrderHom_apply, Order.ofCone_simplicialOrderHom_apply,
      Order.simplicialOf_transMap]

private lemma simplicialTransMap_intStageDim (B : Order.BratteliDiagram) {m n : ℕ} (hmn : m ≤ n) :
    Order.simplicialTransMap B.rank B.intMult m n hmn (B.intStageDim m) = B.intStageDim n := by
  rw [← B.simplicialTransMap_zero_intInitDim m, ← B.simplicialTransMap_zero_intInitDim n]
  exact DirectedSystem.map_map' (Order.simplicialTransMap B.rank B.intMult) (Nat.zero_le m) hmn _

private lemma exists_eq_simplicialTransMap_of_stageOrderHom_eq (B : Order.BratteliDiagram)
    {i j : ℕ} {x : Fin (B.rank i) → ℤ} {y : Fin (B.rank j) → ℤ}
    (h : B.stageOrderHom i x = B.stageOrderHom j y) :
    ∃ (k : ℕ) (hik : i ≤ k) (hjk : j ≤ k),
      Order.simplicialTransMap B.rank B.intMult i k hik x =
        Order.simplicialTransMap B.rank B.intMult j k hjk y := by
  have hof : Order.simplicialOf B.rank B.intMult i x = Order.simplicialOf B.rank B.intMult j y :=
    congrArg (WithCone.ofCone B.limitCone) h
  rw [Order.simplicialOf_def, Order.simplicialOf_def] at hof
  exact Quotient.eq.mp hof

private lemma pi_int_eq_sum_single {r : ℕ} (v : Fin r → ℤ) :
    v = ∑ j : Fin r, v j • Pi.single j (1 : ℤ) := by
  ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Pi.single_eq_of_ne (Ne.symm h)])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

private def simplicialTransOrderHom (B : Order.BratteliDiagram) {m n : ℕ} (hmn : m ≤ n) :
    (Fin (B.rank m) → ℤ) →+o (Fin (B.rank n) → ℤ) where
  toAddMonoidHom := (Order.simplicialTransMap B.rank B.intMult m n hmn).toAddMonoidHom
  monotone' a b hab i := by
    have hnn := Order.mulVec_mem_stdSimplicialCone
      (Order.simplicialTransMatrix_nonneg B.intMult_nonneg hmn)
      (Order.mem_stdSimplicialCone_iff.mpr fun j ↦ sub_nonneg.mpr (hab j))
    have hi : 0 ≤ (Order.simplicialTransMatrix B.rank B.intMult m n hmn).mulVec (b - a) i :=
      Order.mem_stdSimplicialCone_iff.mp hnn i
    rw [Matrix.mulVec_sub, Pi.sub_apply, sub_nonneg] at hi; exact hi

/-- Any ordered homomorphism $\alpha : \mathbb{Z}^r \to_{+o} G_B$ into a Bratteli dimension group
factors through some finite stage $n \ge n_0$. -/
theorem exists_stage_orderHom_lift {r : ℕ} (B : Order.BratteliDiagram)
    (α : (Fin r → ℤ) →+o B.DimensionGroup) (n₀ : ℕ) :
    ∃ (n : ℕ) (_ : n₀ ≤ n) (β : (Fin r → ℤ) →+o (Fin (B.rank n) → ℤ)),
      (B.stageOrderHom n).comp β = α := by
  have hsingle : ∀ j : Fin r, ∃ (k : ℕ) (v : Fin (B.rank k) → ℤ),
      v ∈ Order.stdSimplicialCone (B.rank k) ∧ B.stageOrderHom k v = α (Pi.single j (1 : ℤ)) := by
    intro j
    have hnn : (0 : Fin r → ℤ) ≤ Pi.single j (1 : ℤ) := fun i ↦ by
      by_cases hi : i = j <;> [subst hi; simp [Pi.single_eq_of_ne hi]]; simp
    have hmem : WithCone.ofCone B.limitCone (α (Pi.single j (1 : ℤ))) ∈ B.limitCone :=
      WithCone.nonneg_iff_mem.mp (by simpa only [map_zero] using OrderHomClass.mono α hnn)
    obtain ⟨k, v, hv, hvk⟩ := Order.mem_simplicialLimitCone_iff.mp hmem
    exact ⟨k, v, hv, (WithCone.ofCone B.limitCone).injective hvk⟩
  choose ks vs hvs_cone hvs_eq using hsingle
  let n : ℕ := max n₀ (Finset.univ.sup ks)
  have hkn : ∀ j : Fin r, ks j ≤ n := fun j ↦
    (Finset.le_sup (f := ks) (Finset.mem_univ j)).trans (le_max_right _ _)
  let w : Fin r → Fin (B.rank n) → ℤ := fun j ↦
    Order.simplicialTransMap B.rank B.intMult (ks j) n (hkn j) (vs j)
  have hw_nn : ∀ j i, 0 ≤ w j i := fun j ↦
    Order.mem_stdSimplicialCone_iff.mp <| Order.mulVec_mem_stdSimplicialCone
      (Order.simplicialTransMatrix_nonneg B.intMult_nonneg (hkn j)) (hvs_cone j)
  let M : Matrix (Fin (B.rank n)) (Fin r) ℕ := Matrix.of fun i j ↦ (w j i).toNat
  refine ⟨n, le_max_left _ _, CStarMatrix.orderHomOfNatMatrix M, ?_⟩
  ext v; conv_lhs => rw [pi_int_eq_sum_single v]
  conv_rhs => rw [pi_int_eq_sum_single v]
  simp only [OrderAddMonoidHom.comp_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (v j • ·) ?_
  have hMj : CStarMatrix.orderHomOfNatMatrix M (Pi.single j (1 : ℤ)) = w j := by
    ext i; simp only [CStarMatrix.orderHomOfNatMatrix_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, M, Matrix.of_apply]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one,
      Int.toNat_of_nonneg (hw_nn j i)]
  rw [hMj, stageOrderHom_transMap, hvs_eq j]

/-- Unital stage lifting: if $\alpha : \mathbb{Z}^r \to_{+o} G_B$ sends a dimension vector
$d \in \mathbb{N}^r$ to $u_B$, then $\alpha$ lifts to some finite stage $n \ge n_0$ sending
$d \mapsto d_{B, n}$. -/
theorem exists_stage_orderHom_lift_unital {r : ℕ} (B : Order.BratteliDiagram)
    (d : Fin r → ℕ) (α : (Fin r → ℤ) →+o B.DimensionGroup)
    (hα : α (fun j ↦ (d j : ℤ)) = B.orderUnit) (n₀ : ℕ) :
    ∃ (n : ℕ) (_ : n₀ ≤ n) (β : (Fin r → ℤ) →+o (Fin (B.rank n) → ℤ)),
      (B.stageOrderHom n).comp β = α ∧ β (fun j ↦ (d j : ℤ)) = B.intStageDim n := by
  obtain ⟨n₁, hn₀n₁, β₁, hβ₁⟩ := exists_stage_orderHom_lift B α n₀
  have heq : B.stageOrderHom n₁ (β₁ (fun j ↦ (d j : ℤ))) =
      B.stageOrderHom n₁ (B.intStageDim n₁) := by
    rw [← OrderAddMonoidHom.comp_apply, hβ₁, hα, B.stageOrderHom_intStageDim n₁]
  obtain ⟨n, hn₁n, _, hmap⟩ := exists_eq_simplicialTransMap_of_stageOrderHom_eq B heq
  refine ⟨n, hn₀n₁.trans hn₁n, (simplicialTransOrderHom B hn₁n).comp β₁, ?_, ?_⟩
  · ext v; simp only [OrderAddMonoidHom.comp_apply]
    change B.stageOrderHom n (Order.simplicialTransMap B.rank B.intMult n₁ n hn₁n (β₁ v)) = α v
    rw [stageOrderHom_transMap, ← OrderAddMonoidHom.comp_apply, hβ₁]
  · change Order.simplicialTransMap B.rank B.intMult n₁ n hn₁n (β₁ (fun j ↦ (d j : ℤ))) = _
    rw [hmap, simplicialTransMap_intStageDim]

/-- Stabilized stage lifting: for a unital Bratteli diagram `B`, any
$\alpha : \mathbb{Z}^r \to_{+o} G_B$ lifts to a finite stage $n \ge n_0$ and matrix amplification
$l \ge \max(l_0, 1)$ such that $\beta(d) \le l \cdot d_{B, n}$. -/
theorem exists_stage_orderHom_lift_stabilized {r : ℕ} {B : Order.BratteliDiagram} (hB : B.IsUnital)
    (d : Fin r → ℕ) (α : (Fin r → ℤ) →+o B.DimensionGroup) (n₀ l₀ : ℕ) :
    ∃ (n l : ℕ) (_ : n₀ ≤ n) (_ : l₀ ≤ l) (_ : 1 ≤ l)
      (β : (Fin r → ℤ) →+o (Fin (B.rank n) → ℤ)),
      (B.stageOrderHom n).comp β = α ∧
        β (fun j ↦ (d j : ℤ)) ≤ fun i ↦ ((l * B.stageDim n i : ℕ) : ℤ) := by
  obtain ⟨n, hn₀n, β, hβ⟩ := exists_stage_orderHom_lift B α n₀
  let u : Fin (B.rank n) → ℤ := β (fun j ↦ (d j : ℤ))
  let l : ℕ := max (max l₀ 1) (Finset.univ.sup fun i : Fin (B.rank n) ↦ (u i).toNat)
  refine ⟨n, l, hn₀n, (le_max_left l₀ 1).trans (le_max_left _ _),
    (le_max_right l₀ 1).trans (le_max_left _ _), β, hβ, fun i ↦ ?_⟩
  exact (Int.self_le_toNat (u i)).trans <| (Int.ofNat_le.mpr <|
    (Finset.le_sup (f := fun j : Fin (B.rank n) ↦ (u j).toNat) (Finset.mem_univ i)).trans
      (le_max_right _ _)).trans <|
    Int.ofNat_le.mpr (Nat.le_mul_of_pos_right l (B.one_le_stageDim hB n i))

/-- Eventual finite-stage agreement: if two additive maps $\beta_1, \beta_2 : \mathbb{Z}^r \to_+
\mathbb{Z}^{\mathrm{rank}(m)}$ become equal in `B.DimensionGroup`, they agree after composing
with `Order.simplicialTransMap` to some finite stage $m' \ge m$. -/
theorem exists_stage_simplicialTransMap_eq {r : ℕ} (B : Order.BratteliDiagram) {m : ℕ}
    (β₁ β₂ : (Fin r → ℤ) →+ (Fin (B.rank m) → ℤ))
    (heq : ∀ v : Fin r → ℤ, B.stageOrderHom m (β₁ v) = B.stageOrderHom m (β₂ v)) :
    ∃ (m' : ℕ) (hmm' : m ≤ m'), ∀ v : Fin r → ℤ,
      Order.simplicialTransMap B.rank B.intMult m m' hmm' (β₁ v) =
        Order.simplicialTransMap B.rank B.intMult m m' hmm' (β₂ v) := by
  have hsingle : ∀ j : Fin r, ∃ (k : ℕ) (hmk : m ≤ k),
      Order.simplicialTransMap B.rank B.intMult m k hmk (β₁ (Pi.single j (1 : ℤ))) =
        Order.simplicialTransMap B.rank B.intMult m k hmk (β₂ (Pi.single j (1 : ℤ))) := fun j ↦ by
    obtain ⟨k, hmk, _, hk⟩ :=
      exists_eq_simplicialTransMap_of_stageOrderHom_eq B (heq (Pi.single j 1))
    exact ⟨k, hmk, hk⟩
  choose ks hks hks_eq using hsingle
  let m' : ℕ := max m (Finset.univ.sup ks)
  have hkm' : ∀ j : Fin r, ks j ≤ m' := fun j ↦
    (Finset.le_sup (f := ks) (Finset.mem_univ j)).trans (le_max_right _ _)
  refine ⟨m', le_max_left _ _, fun v ↦ ?_⟩
  rw [pi_int_eq_sum_single v, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  refine congrArg (v j • ·) ?_
  rw [← DirectedSystem.map_map' (Order.simplicialTransMap B.rank B.intMult) (hks j) (hkm' j),
    ← DirectedSystem.map_map' (Order.simplicialTransMap B.rank B.intMult) (hks j) (hkm' j),
    hks_eq j]

private lemma orderedK0MultiMatrixIsoPi_map_bratteliConnect_eq {B : Order.BratteliDiagram}
    (hB : B.IsUnital) {m n : ℕ} (hmn : m ≤ n)
    [∀ i, NeZero (B.stageDim m i)] [∀ j, NeZero (B.stageDim n j)]
    (g : OrderedK0 (BratteliStage B m)) :
    orderedK0MultiMatrixIsoPi (B.stageDim n)
        (WithCone.toCone _ (OrderedK0.map (bratteliConnect B hmn) g)) =
      Order.simplicialTransMap B.rank B.intMult m n hmn
        (orderedK0MultiMatrixIsoPi (B.stageDim m) (WithCone.toCone _ g)) := by
  suffices ∀ (k : ℕ) (hmk : m ≤ k) [∀ j, NeZero (B.stageDim k j)],
      orderedK0MultiMatrixIsoPi (B.stageDim k)
          (WithCone.toCone _ (OrderedK0.map (bratteliConnect B hmk) g)) =
        Order.simplicialTransMap B.rank B.intMult m k hmk
          (orderedK0MultiMatrixIsoPi (B.stageDim m) (WithCone.toCone _ g)) from this n hmn
  intro k hmk
  induction k, hmk using Nat.le_induction with
  | base =>
    intro _
    rw [bratteliConnect_refl, orderedK0_map_eq_id (StarAlgHom.id ℂ _) fun _ ↦ rfl,
      AddMonoidHom.id_apply, Order.simplicialTransMap_apply, Order.simplicialTransMatrix_self,
      Matrix.one_mulVec]
  | succ k hle ih =>
    intro _
    have _ : ∀ j, NeZero (B.stageDim k j) := neZero_stageDim hB k
    have hcomp : OrderedK0.map (bratteliConnect B (Nat.le_succ_of_le hle)) g =
        OrderedK0.map (bratteliStep B k) (OrderedK0.map (bratteliConnect B hle) g) :=
      (DFunLike.congr_fun (orderedK0_map_comp_eq (bratteliStep B k) (bratteliConnect B hle)
        (bratteliConnect B (Nat.le_succ_of_le hle)) fun x ↦ by
          rw [← bratteliConnect_succ, bratteliConnect_apply_bratteliConnect]) g).symm
    rw [hcomp, bratteliStep_def]
    exact (CStarMatrix.orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixHom
      (c := B.stageDim k) (b := B.stageDim (k + 1)) (B.mult k) (fun _ ↦ rfl) _).trans <| by
        rw [ih, Order.simplicialTransMap_apply, Order.simplicialTransMap_apply,
          Order.simplicialTransMatrix_succ_of_le B.rank B.intMult hle, ← Matrix.mulVec_mulVec]; rfl

private def piK0Map {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    {F : Type*} [FunLike F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)]
    [NonUnitalRingHomClass F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)]
    [StarHomClass F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)] (f : F) :
    (Fin r₁ → ℤ) →+ (Fin r₂ → ℤ) :=
  (orderedK0MultiMatrixIsoPi d₂).toAddEquiv.toAddMonoidHom.comp <|
    (WithCone.toCone _).toAddMonoidHom.comp <|
      (OrderedK0.map f).comp <|
        (WithCone.ofCone _).toAddMonoidHom.comp
          (orderedK0MultiMatrixIsoPi d₁).symm.toAddEquiv.toAddMonoidHom

private lemma piK0Map_apply {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    {F : Type*} [FunLike F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)]
    [NonUnitalRingHomClass F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)]
    [StarHomClass F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)] (f : F)
    (g : OrderedK0 (MultiMatrixCStar d₁)) :
    piK0Map f (orderedK0MultiMatrixIsoPi d₁ (WithCone.toCone _ g)) =
      orderedK0MultiMatrixIsoPi d₂ (WithCone.toCone _ (OrderedK0.map f g)) := by
  change orderedK0MultiMatrixIsoPi d₂ (WithCone.toCone _ (OrderedK0.map f (WithCone.ofCone _
    ((orderedK0MultiMatrixIsoPi d₁).symm (orderedK0MultiMatrixIsoPi d₁ (WithCone.toCone _ g))))))
    = _
  rw [OrderAddMonoidIso.symm_apply_apply, WithCone.ofCone_toCone]

/-- Eventual unitary conjugacy (unital stages): if two unital $*$-homomorphisms
$f_1, f_2 : A_d \to \mathrm{BratteliStage}(B, n)$ induce the same map into `B.DimensionGroup`,
there exist $n' \ge n$ and $u \in \mathcal{U}(\mathrm{BratteliStage}(B, n'))$ intertwining their
compositions with `bratteliConnect`. -/
theorem exists_stage_unitary_conj_of_dimensionGroup_eq {r : ℕ} {d : Fin r → ℕ}
    [∀ i, NeZero (d i)] {B : Order.BratteliDiagram} (hB : B.IsUnital) {n : ℕ}
    [∀ i, NeZero (B.stageDim n i)]
    (f₁ f₂ : MultiMatrixCStar d →⋆ₐ[ℂ] BratteliStage B n)
    (heq : ∀ g : OrderedK0 (MultiMatrixCStar d),
      B.stageOrderHom n (orderedK0MultiMatrixIsoPi (B.stageDim n)
          (WithCone.toCone _ (OrderedK0.map f₁ g))) =
        B.stageOrderHom n (orderedK0MultiMatrixIsoPi (B.stageDim n)
          (WithCone.toCone _ (OrderedK0.map f₂ g)))) :
    ∃ (n' : ℕ) (hnn' : n ≤ n') (u : unitary (BratteliStage B n')),
      ∀ x : MultiMatrixCStar d,
        bratteliConnect B hnn' (f₂ x) =
          (u : BratteliStage B n') * bratteliConnect B hnn' (f₁ x) *
            star (u : BratteliStage B n') := by
  have hβeq : ∀ v, B.stageOrderHom n (piK0Map f₁ v) = B.stageOrderHom n (piK0Map f₂ v) := fun v ↦ by
    let g := WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi d).symm v)
    have hv : orderedK0MultiMatrixIsoPi d (WithCone.toCone _ g) = v := by simp [g]
    rw [← hv, piK0Map_apply, piK0Map_apply]; exact heq g
  obtain ⟨n', hnn', hn'⟩ := exists_stage_simplicialTransMap_eq B (piK0Map f₁) (piK0Map f₂) hβeq
  have _ : ∀ i, NeZero (B.stageDim n' i) := neZero_stageDim hB n'
  have hK0 : OrderedK0.map ((bratteliConnect B hnn').comp f₁) =
      OrderedK0.map ((bratteliConnect B hnn').comp f₂) := by
    ext g; apply (WithCone.toCone _).injective
    apply (orderedK0MultiMatrixIsoPi (B.stageDim n')).injective
    change orderedK0MultiMatrixIsoPi (B.stageDim n') _ =
      orderedK0MultiMatrixIsoPi (B.stageDim n') _
    have hc₁ := orderedK0_map_comp_eq (bratteliConnect B hnn') f₁
      ((bratteliConnect B hnn').comp f₁) (fun _ ↦ rfl)
    have hc₂ := orderedK0_map_comp_eq (bratteliConnect B hnn') f₂
      ((bratteliConnect B hnn').comp f₂) (fun _ ↦ rfl)
    rw [show OrderedK0.map ((bratteliConnect B hnn').comp f₁) g =
          OrderedK0.map (bratteliConnect B hnn') (OrderedK0.map f₁ g) from
          (DFunLike.congr_fun hc₁ g).symm,
      show OrderedK0.map ((bratteliConnect B hnn').comp f₂) g =
          OrderedK0.map (bratteliConnect B hnn') (OrderedK0.map f₂ g) from
          (DFunLike.congr_fun hc₂ g).symm,
      orderedK0MultiMatrixIsoPi_map_bratteliConnect_eq hB hnn',
      orderedK0MultiMatrixIsoPi_map_bratteliConnect_eq hB hnn',
      ← piK0Map_apply, ← piK0Map_apply]
    exact hn' _
  obtain ⟨u, hu⟩ := (CStarMatrix.exists_unitary_conj_multiMatrix_unital_iff_orderedK0_map_eq
    ((bratteliConnect B hnn').comp f₁) ((bratteliConnect B hnn').comp f₂)).mpr hK0
  exact ⟨n', hnn', u, hu⟩

/-- Eventual unitary conjugacy (stabilized matrix-amplified stages): if two non-unital
$*$-homomorphisms $f_1, f_2 : A_d \to \mathrm{MultiMatrixCStar}(l \cdot d_{B, n})$ ($l \ge 1$)
induce the same map into `B.DimensionGroup`, there exist $n' \ge n$ and a unitary $u$ in stage
$(n', l)$ intertwining their compositions with `stabilizedStageConnect`. -/
theorem exists_stabilizedStage_unitary_conj_of_dimensionGroup_eq {r : ℕ} {d : Fin r → ℕ}
    [∀ i, NeZero (d i)] {B : Order.BratteliDiagram} (hB : B.IsUnital) {n l : ℕ} [NeZero l]
    [∀ i, NeZero (l * B.stageDim n i)]
    (f₁ f₂ : MultiMatrixCStar d →⋆ₙₐ[ℂ] MultiMatrixCStar (fun i ↦ l * B.stageDim n i))
    (heq : ∀ g : OrderedK0 (MultiMatrixCStar d),
      B.stageOrderHom n (orderedK0MultiMatrixIsoPi (fun i ↦ l * B.stageDim n i)
          (WithCone.toCone _ (OrderedK0.map f₁ g))) =
        B.stageOrderHom n (orderedK0MultiMatrixIsoPi (fun i ↦ l * B.stageDim n i)
          (WithCone.toCone _ (OrderedK0.map f₂ g)))) :
    ∃ (n' : ℕ) (hnn' : n ≤ n')
      (u : unitary (MultiMatrixCStar (fun i ↦ l * B.stageDim n' i))),
      ∀ x : MultiMatrixCStar d,
        stabilizedStageConnect B hnn' (le_refl l) (f₂ x) =
          (u : MultiMatrixCStar (fun i ↦ l * B.stageDim n' i)) *
            stabilizedStageConnect B hnn' (le_refl l) (f₁ x) *
            star (u : MultiMatrixCStar (fun i ↦ l * B.stageDim n' i)) := by
  have hβeq : ∀ v, B.stageOrderHom n (piK0Map f₁ v) = B.stageOrderHom n (piK0Map f₂ v) := fun v ↦ by
    let g := WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi d).symm v)
    have hv : orderedK0MultiMatrixIsoPi d (WithCone.toCone _ g) = v := by simp [g]
    rw [← hv, piK0Map_apply, piK0Map_apply]; exact heq g
  obtain ⟨n', hnn', hn'⟩ := exists_stage_simplicialTransMap_eq B (piK0Map f₁) (piK0Map f₂) hβeq
  have _ : ∀ i, NeZero (B.stageDim n' i) := neZero_stageDim hB n'
  have _ : ∀ i, NeZero (l * B.stageDim n' i) := fun _ ↦ inferInstance
  have hK0 : OrderedK0.map ((stabilizedStageConnect B hnn' (le_refl l)).comp f₁) =
      OrderedK0.map ((stabilizedStageConnect B hnn' (le_refl l)).comp f₂) := by
    ext g; apply (WithCone.toCone _).injective
    apply (orderedK0MultiMatrixIsoPi (fun i ↦ l * B.stageDim n' i)).injective
    change orderedK0MultiMatrixIsoPi (fun i ↦ l * B.stageDim n' i) _ =
      orderedK0MultiMatrixIsoPi (fun i ↦ l * B.stageDim n' i) _
    have hc₁ := orderedK0_map_comp_eq (stabilizedStageConnect B hnn' (le_refl l)) f₁
      ((stabilizedStageConnect B hnn' (le_refl l)).comp f₁) (fun _ ↦ rfl)
    have hc₂ := orderedK0_map_comp_eq (stabilizedStageConnect B hnn' (le_refl l)) f₂
      ((stabilizedStageConnect B hnn' (le_refl l)).comp f₂) (fun _ ↦ rfl)
    rw [show OrderedK0.map ((stabilizedStageConnect B hnn' (le_refl l)).comp f₁) g =
          OrderedK0.map (stabilizedStageConnect B hnn' (le_refl l)) (OrderedK0.map f₁ g) from
          (DFunLike.congr_fun hc₁ g).symm,
      show OrderedK0.map ((stabilizedStageConnect B hnn' (le_refl l)).comp f₂) g =
          OrderedK0.map (stabilizedStageConnect B hnn' (le_refl l)) (OrderedK0.map f₂ g) from
          (DFunLike.congr_fun hc₂ g).symm,
      orderedK0MultiMatrixIsoPi_map_stabilizedStageConnect hB hnn' (le_refl l),
      orderedK0MultiMatrixIsoPi_map_stabilizedStageConnect hB hnn' (le_refl l),
      ← piK0Map_apply, ← piK0Map_apply]
    exact hn' _
  obtain ⟨u, hu⟩ := (CStarMatrix.exists_unitary_conj_multiMatrix_iff_orderedK0_map_eq
    ((stabilizedStageConnect B hnn' (le_refl l)).comp f₁)
    ((stabilizedStageConnect B hnn' (le_refl l)).comp f₂)).mpr hK0
  exact ⟨n', hnn', u, hu⟩

end StageLifting

/-! ### Section 2: Elliott's 1976 Unital Classification Theorem for Bratteli AF $C^*$-Algebras -/

section UnitalElliott

private def InducesUnitalK0 {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup →+o B₂.DimensionGroup) {m n : ℕ}
    (f : BratteliStage B₁ m →⋆ₐ[ℂ] BratteliStage B₂ n) : Prop :=
  have _ := neZero_stageDim hB₁ m; have _ := neZero_stageDim hB₂ n
  ∀ g : OrderedK0 (BratteliStage B₁ m),
    B₂.stageOrderHom n (orderedK0MultiMatrixIsoPi (B₂.stageDim n)
        (WithCone.toCone _ (OrderedK0.map f g))) =
      φ (B₁.stageOrderHom m (orderedK0MultiMatrixIsoPi (B₁.stageDim m) (WithCone.toCone _ g)))

private lemma exists_unital_stage_hom_of_iso {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup →+o B₂.DimensionGroup) (hφ : φ B₁.orderUnit = B₂.orderUnit)
    (m n₀ : ℕ) :
    ∃ (n : ℕ) (_ : n₀ ≤ n) (f : BratteliStage B₁ m →⋆ₐ[ℂ] BratteliStage B₂ n),
      InducesUnitalK0 hB₁ hB₂ φ f := by
  have _ := neZero_stageDim hB₁ m
  have hαu : (φ.comp (B₁.stageOrderHom m)) (fun i ↦ (B₁.stageDim m i : ℤ)) = B₂.orderUnit := by
    change φ (B₁.stageOrderHom m (B₁.intStageDim m)) = B₂.orderUnit
    rw [B₁.stageOrderHom_intStageDim m, hφ]
  obtain ⟨n, hn₀n, β, hβ_comp, hβ_unit⟩ :=
    exists_stage_orderHom_lift_unital B₂ (B₁.stageDim m) (φ.comp (B₁.stageOrderHom m)) hαu n₀
  have _ := neZero_stageDim hB₂ n
  obtain ⟨f, hf⟩ := CStarMatrix.exists_starAlgHom_of_pi_orderHom_eq
    (d₁ := B₁.stageDim m) (d₂ := B₂.stageDim n) β hβ_unit
  refine ⟨n, hn₀n, f, fun g ↦ ?_⟩
  rw [hf g, ← OrderAddMonoidHom.comp_apply, hβ_comp, OrderAddMonoidHom.comp_apply]

private lemma exists_unital_intertwining_step {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup) (hφ : φ B₁.orderUnit = B₂.orderUnit)
    {m n : ℕ} (f : BratteliStage B₁ m →⋆ₐ[ℂ] BratteliStage B₂ n)
    (hf : InducesUnitalK0 hB₁ hB₂ (orderIsoToHom φ) f) (m₀ : ℕ) :
    ∃ (m' : ℕ) (hmm' : m ≤ m') (_ : m₀ ≤ m')
      (g : BratteliStage B₂ n →⋆ₐ[ℂ] BratteliStage B₁ m'),
      (∀ x, g (f x) = bratteliConnect B₁ hmm' x) ∧
        InducesUnitalK0 hB₂ hB₁ (orderIsoToHom φ.symm) g := by
  have _ := neZero_stageDim hB₁ m; have _ := neZero_stageDim hB₂ n
  have hφ' : orderIsoToHom φ.symm B₂.orderUnit = B₁.orderUnit := by
    change φ.symm B₂.orderUnit = B₁.orderUnit; rw [← hφ, OrderAddMonoidIso.symm_apply_apply]
  obtain ⟨m₁, hm₁_le, g₀, hg₀⟩ :=
    exists_unital_stage_hom_of_iso hB₂ hB₁ (orderIsoToHom φ.symm) hφ' n (max m m₀)
  have _ := neZero_stageDim hB₁ m₁
  have hmm₁ : m ≤ m₁ := (le_max_left m m₀).trans hm₁_le
  have hm₀m₁ : m₀ ≤ m₁ := (le_max_right m m₀).trans hm₁_le
  have hmatch : ∀ x : OrderedK0 (BratteliStage B₁ m),
      B₁.stageOrderHom m₁ (orderedK0MultiMatrixIsoPi (B₁.stageDim m₁)
          (WithCone.toCone _ (OrderedK0.map (g₀.comp f) x))) =
        B₁.stageOrderHom m₁ (orderedK0MultiMatrixIsoPi (B₁.stageDim m₁)
          (WithCone.toCone _ (OrderedK0.map (bratteliConnect B₁ hmm₁) x))) := fun x ↦ by
    have hc := orderedK0_map_comp_eq g₀ f (g₀.comp f) (fun _ ↦ rfl)
    rw [show OrderedK0.map (g₀.comp f) x = OrderedK0.map g₀ (OrderedK0.map f x) from
          (DFunLike.congr_fun hc x).symm,
      hg₀ (OrderedK0.map f x), hf x,
      show orderIsoToHom φ.symm (orderIsoToHom φ _) = _ from
        OrderAddMonoidIso.symm_apply_apply φ _,
      orderedK0MultiMatrixIsoPi_map_bratteliConnect_eq hB₁ hmm₁, stageOrderHom_transMap]
  obtain ⟨m', hm₁m', u, hu⟩ :=
    exists_stage_unitary_conj_of_dimensionGroup_eq hB₁ (g₀.comp f) (bratteliConnect B₁ hmm₁) hmatch
  have _ := neZero_stageDim hB₁ m'
  let g : BratteliStage B₂ n →⋆ₐ[ℂ] BratteliStage B₁ m' :=
    (Unitary.conjStarAlgAut ℂ (BratteliStage B₁ m') u).toStarAlgHom.comp
      ((bratteliConnect B₁ hm₁m').comp g₀)
  refine ⟨m', hmm₁.trans hm₁m', hm₀m₁.trans hm₁m', g, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hux := hu x; rw [bratteliConnect_apply_bratteliConnect] at hux; exact hux.symm
  · have hconj : OrderedK0.map ((bratteliConnect B₁ hm₁m').comp g₀) = OrderedK0.map g :=
      CStarMatrix.orderedK0_map_eq_of_unitary_conj u fun _ ↦ rfl
    have hc := orderedK0_map_comp_eq (bratteliConnect B₁ hm₁m') g₀
      ((bratteliConnect B₁ hm₁m').comp g₀) (fun _ ↦ rfl)
    rw [← DFunLike.congr_fun hconj y,
      show OrderedK0.map ((bratteliConnect B₁ hm₁m').comp g₀) y =
        OrderedK0.map (bratteliConnect B₁ hm₁m') (OrderedK0.map g₀ y) from
        (DFunLike.congr_fun hc y).symm,
      orderedK0MultiMatrixIsoPi_map_bratteliConnect_eq hB₁ hm₁m', stageOrderHom_transMap]
    exact hg₀ y

private structure UnitalStep {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup) where
  a : ℕ
  b : ℕ
  f : BratteliStage B₁ a →⋆ₐ[ℂ] BratteliStage B₂ b
  hf : InducesUnitalK0 hB₁ hB₂ (orderIsoToHom φ) f

private structure UnitalTransition {B₁ B₂ : Order.BratteliDiagram}
    {hB₁ : B₁.IsUnital} {hB₂ : B₂.IsUnital}
    {φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup} (s : UnitalStep hB₁ hB₂ φ) where
  next : UnitalStep hB₁ hB₂ φ
  ha : s.a < next.a
  hb : s.b < next.b
  g : BratteliStage B₂ s.b →⋆ₐ[ℂ] BratteliStage B₁ next.a
  hgf : ∀ x, g (s.f x) = bratteliConnect B₁ ha.le x
  hfg : ∀ y, next.f (g y) = bratteliConnect B₂ hb.le y

private lemma nonempty_unitalTransition {B₁ B₂ : Order.BratteliDiagram}
    {hB₁ : B₁.IsUnital} {hB₂ : B₂.IsUnital}
    {φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup} (hφ : φ B₁.orderUnit = B₂.orderUnit)
    (s : UnitalStep hB₁ hB₂ φ) : Nonempty (UnitalTransition s) := by
  obtain ⟨a', _, ha_gt, g, hgf, hg⟩ :=
    exists_unital_intertwining_step hB₁ hB₂ φ hφ s.f s.hf (s.a + 1)
  have hφ' : φ.symm B₂.orderUnit = B₁.orderUnit := by
    rw [← hφ, OrderAddMonoidIso.symm_apply_apply]
  obtain ⟨b', _, hb_gt, f', hfg, hf'⟩ :=
    exists_unital_intertwining_step hB₂ hB₁ φ.symm hφ' g hg (s.b + 1)
  exact ⟨⟨⟨a', b', f', hf'⟩, Nat.lt_of_succ_le ha_gt, Nat.lt_of_succ_le hb_gt, g, hgf, hfg⟩⟩

private lemma id_le_of_strict_step {s : ℕ → ℕ} (hs : ∀ k, s k < s (k + 1)) : ∀ k, k ≤ s k
  | 0 => Nat.zero_le _
  | k + 1 => Nat.succ_le_of_lt ((id_le_of_strict_step hs k).trans_lt (hs k))

private lemma mono_of_strict_step {s : ℕ → ℕ} (hs : ∀ k, s k < s (k + 1)) {i j : ℕ} (hij : i ≤ j) :
    s i ≤ s j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (hs k).le

private lemma orderedK0_congrStarAlgEquiv_map {A B C : Type*} [Ring A] [StarRing A] [Ring B]
    [StarRing B] [Ring C] [StarRing C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
    (e : B ≃⋆ₐ[ℂ] C) (f : A →⋆ₐ[ℂ] B) (h₁ : A →⋆ₐ[ℂ] C) (h₂ : B →⋆ₐ[ℂ] C)
    (he : ∀ x, e x = h₂ x) (hcomm : ∀ x, h₂ (f x) = h₁ x) (g : OrderedK0 A) :
    OrderedK0.congrStarAlgEquiv e (OrderedK0.map f g) = OrderedK0.map h₁ g := by
  rw [OrderedK0.congrStarAlgEquiv_apply,
    DFunLike.congr_fun (OrderedK0.map_congr (φ := e) (ψ := h₂) he) (OrderedK0.map f g)]
  exact DFunLike.congr_fun (orderedK0_map_comp_eq h₂ f h₁ hcomm) g

/-- **Elliott's 1976 Unital Classification Theorem (lifting form)**: every order-unit-preserving
ordered group isomorphism $\varphi : (G_{B_1}, u_{B_1}) \simeq_{+o} (G_{B_2}, u_{B_2})$ between
unital Bratteli diagrams lifts to a unital $*$-isomorphism
`e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂` inducing $\varphi$ on $K_0$. -/
theorem exists_starAlgEquiv_of_dimensionGroupIso {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup) (hφ : φ B₁.orderUnit = B₂.orderUnit) :
    ∃ e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂,
      dimensionGroupIsoOfStarAlgEquiv hB₁ hB₂ e = φ := by
  obtain ⟨b₀, _, f₀, hf₀⟩ :=
    exists_unital_stage_hom_of_iso hB₁ hB₂ (orderIsoToHom φ) hφ 0 0
  let step : ∀ s : UnitalStep hB₁ hB₂ φ, UnitalTransition s :=
    fun s ↦ Classical.choice (nonempty_unitalTransition hφ s)
  let seq : ℕ → UnitalStep hB₁ hB₂ φ := Nat.rec ⟨0, b₀, f₀, hf₀⟩ fun _ s ↦ (step s).next
  let a (k : ℕ) := (seq k).a; let b (k : ℕ) := (seq k).b
  let f (k : ℕ) := (seq k).f; let g (k : ℕ) := (step (seq k)).g
  have ha_lt (k : ℕ) : a k < a (k + 1) := (step (seq k)).ha
  have hb_lt (k : ℕ) : b k < b (k + 1) := (step (seq k)).hb
  have ha_ge := id_le_of_strict_step ha_lt; have hb_ge := id_le_of_strict_step hb_lt
  have ha_le {i j} (hij : i ≤ j) : a i ≤ a j := mono_of_strict_step ha_lt hij
  have hb_le {i j} (hij : i ≤ j) : b i ≤ b j := mono_of_strict_step hb_lt hij
  have hgf (k : ℕ) := (step (seq k)).hgf; have hfg (k : ℕ) := (step (seq k)).hfg
  have hf_comm : ∀ {i j : ℕ} (hij : i ≤ j) (x : BratteliStage B₁ (a i)),
      f j (bratteliConnect B₁ (ha_le hij) x) = bratteliConnect B₂ (hb_le hij) (f i x) := by
    intro i j hij x
    induction j, hij using Nat.le_induction with
    | base => simp [bratteliConnect_refl]
    | succ k hik ih =>
      rw [← bratteliConnect_apply_bratteliConnect B₁ (ha_le hik) (ha_lt k).le,
        ← hgf k (bratteliConnect B₁ (ha_le hik) x), hfg k, ih,
        bratteliConnect_apply_bratteliConnect]
  have hg_comm : ∀ {i j : ℕ} (hij : i ≤ j) (y : BratteliStage B₂ (b i)),
      g j (bratteliConnect B₂ (hb_le hij) y) =
        bratteliConnect B₁ (ha_le (Nat.succ_le_succ hij)) (g i y) := by
    intro i j hij y
    induction j, hij using Nat.le_induction with
    | base => simp [bratteliConnect_refl]
    | succ k hik ih =>
      rw [← bratteliConnect_apply_bratteliConnect B₂ (hb_le hik) (hb_lt k).le,
        ← hfg k (bratteliConnect B₂ (hb_le hik) y), hgf (k + 1), ih,
        bratteliConnect_apply_bratteliConnect]
  let φStage (m : ℕ) : BratteliStage B₁ m →⋆ₐ[ℂ] BratteliAFAlgebra B₂ :=
    ((bratteliEmbed B₂ (b m)).comp (f m)).comp (bratteliConnect B₁ (ha_ge m))
  have hφStage : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : BratteliStage B₁ m),
      φStage n (bratteliConnect B₁ hmn x) = φStage m x := fun m n hmn x ↦ by
    change bratteliEmbed B₂ (b n) (f n (bratteliConnect B₁ (ha_ge n) (bratteliConnect B₁ hmn x))) =
      bratteliEmbed B₂ (b m) (f m (bratteliConnect B₁ (ha_ge m) x))
    rw [bratteliConnect_apply_bratteliConnect,
      ← bratteliConnect_apply_bratteliConnect B₁ (ha_ge m) (ha_le hmn),
      hf_comm hmn, bratteliEmbed_bratteliConnect]
  let ψStage (n : ℕ) : BratteliStage B₂ n →⋆ₐ[ℂ] BratteliAFAlgebra B₁ :=
    ((bratteliEmbed B₁ (a (n + 1))).comp (g n)).comp (bratteliConnect B₂ (hb_ge n))
  have hψStage : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (y : BratteliStage B₂ m),
      ψStage n (bratteliConnect B₂ hmn y) = ψStage m y := fun m n hmn y ↦ by
    change bratteliEmbed B₁ (a (n + 1))
        (g n (bratteliConnect B₂ (hb_ge n) (bratteliConnect B₂ hmn y))) =
      bratteliEmbed B₁ (a (m + 1)) (g m (bratteliConnect B₂ (hb_ge m) y))
    rw [bratteliConnect_apply_bratteliConnect,
      ← bratteliConnect_apply_bratteliConnect B₂ (hb_ge m) (hb_le hmn),
      hg_comm hmn, bratteliEmbed_bratteliConnect]
  let Φ := bratteliLift B₁ φStage hφStage; let Ψ := bratteliLift B₂ ψStage hψStage
  have hΦ_stage (k : ℕ) (x : BratteliStage B₁ (a k)) :
      Φ (bratteliEmbed B₁ (a k) x) = bratteliEmbed B₂ (b k) (f k x) := by
    rw [bratteliLift_bratteliEmbed]
    change bratteliEmbed B₂ (b (a k)) (f (a k) (bratteliConnect B₁ (ha_ge (a k)) x)) = _
    rw [hf_comm (ha_ge k) x, bratteliEmbed_bratteliConnect]
  have hΨ_stage (k : ℕ) (y : BratteliStage B₂ (b k)) :
      Ψ (bratteliEmbed B₂ (b k) y) = bratteliEmbed B₁ (a (k + 1)) (g k y) := by
    rw [bratteliLift_bratteliEmbed]
    change bratteliEmbed B₁ (a (b k + 1)) (g (b k) (bratteliConnect B₂ (hb_ge (b k)) y)) = _
    rw [hg_comm (hb_ge k) y, bratteliEmbed_bratteliConnect]
  have hΨΦ : Ψ.comp Φ = StarAlgHom.id ℂ (BratteliAFAlgebra B₁) :=
    bratteliAFAlgebra_hom_ext fun m x ↦ by
      change Ψ (Φ (bratteliEmbed B₁ m x)) = bratteliEmbed B₁ m x
      rw [← bratteliEmbed_bratteliConnect B₁ (ha_ge m) x, hΦ_stage m, hΨ_stage m, hgf m,
        bratteliEmbed_bratteliConnect, bratteliEmbed_bratteliConnect]
  have hΦΨ : Φ.comp Ψ = StarAlgHom.id ℂ (BratteliAFAlgebra B₂) :=
    bratteliAFAlgebra_hom_ext fun n y ↦ by
      change Φ (Ψ (bratteliEmbed B₂ n y)) = bratteliEmbed B₂ n y
      rw [← bratteliEmbed_bratteliConnect B₂ (hb_ge n) y, hΨ_stage n, hΦ_stage (n + 1), hfg n,
        bratteliEmbed_bratteliConnect, bratteliEmbed_bratteliConnect]
  let e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂ :=
    { toFun := Φ, invFun := Ψ, left_inv := DFunLike.congr_fun hΨΦ,
      right_inv := DFunLike.congr_fun hΦΨ, map_mul' := map_mul Φ, map_add' := map_add Φ,
      map_smul' := map_smul Φ, map_star' := map_star Φ }
  refine ⟨e, ?_⟩; ext z
  obtain ⟨m, v, hv⟩ := Order.exists_simplicialOf B₁.rank B₁.intMult (WithCone.ofCone B₁.limitCone z)
  have hz : z = B₁.stageOrderHom (a m)
      (Order.simplicialTransMap B₁.rank B₁.intMult m (a m) (ha_ge m) v) :=
    (WithCone.ofCone B₁.limitCone).injective <| by
      rw [Order.ofCone_simplicialOrderHom_apply, Order.simplicialOf_transMap, hv]
  have _ := neZero_stageDim hB₁ (a m); have _ := neZero_stageDim hB₂ (b m)
  let x₀ : OrderedK0 (BratteliStage B₁ (a m)) := WithCone.ofCone _
    ((orderedK0MultiMatrixIsoPi (B₁.stageDim (a m))).symm
      (Order.simplicialTransMap B₁.rank B₁.intMult m (a m) (ha_ge m) v))
  have hz_eq : orderedK0BratteliAFEquiv hB₁
      (WithCone.toCone _ (OrderedK0.map (bratteliEmbed B₁ (a m)) x₀)) = z := by
    rw [orderedK0BratteliAFEquiv_map_bratteliEmbed hB₁ (a m)]
    simpa only [x₀, WithCone.toCone_ofCone, OrderAddMonoidIso.apply_symm_apply] using hz.symm
  rw [← hz_eq, dimensionGroupIsoOfStarAlgEquiv_apply,
    orderedK0_congrStarAlgEquiv_map e (bratteliEmbed B₁ (a m))
      ((bratteliEmbed B₂ (b m)).comp (f m)) Φ (fun _ ↦ rfl) (hΦ_stage m) x₀]
  have hc := orderedK0_map_comp_eq (bratteliEmbed B₂ (b m)) (f m)
    ((bratteliEmbed B₂ (b m)).comp (f m)) (fun _ ↦ rfl)
  rw [show OrderedK0.map ((bratteliEmbed B₂ (b m)).comp (f m)) x₀ =
        OrderedK0.map (bratteliEmbed B₂ (b m)) (OrderedK0.map (f m) x₀) from
        (DFunLike.congr_fun hc x₀).symm,
    orderedK0BratteliAFEquiv_map_bratteliEmbed hB₂ (b m),
    orderedK0BratteliAFEquiv_map_bratteliEmbed hB₁ (a m)]
  exact (seq m).hf x₀

/-- **Elliott's 1976 Unital Classification Theorem (dimension-group form)**: two unital Bratteli AF
$C^*$-algebras are unitally $*$-isomorphic iff their dimension groups admit an
order-unit-preserving ordered group isomorphism. -/
theorem nonempty_starAlgEquiv_bratteliAF_iff {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital) :
    Nonempty (BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂) ↔
      ∃ φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup, φ B₁.orderUnit = B₂.orderUnit :=
  ⟨fun ⟨e⟩ ↦ ⟨dimensionGroupIsoOfStarAlgEquiv hB₁ hB₂ e,
      dimensionGroupIsoOfStarAlgEquiv_orderUnit hB₁ hB₂ e⟩,
   fun ⟨φ, hφ⟩ ↦ let ⟨e, _⟩ := exists_starAlgEquiv_of_dimensionGroupIso hB₁ hB₂ φ hφ; ⟨e⟩⟩

/-- **Elliott's 1976 Unital Classification Theorem ($K_0$ form)**: two unital Bratteli AF
$C^*$-algebras are unitally $*$-isomorphic iff their pointed ordered $K_0$-groups are isomorphic
preserving $[1]_0$. -/
theorem nonempty_starAlgEquiv_bratteliAF_iff_orderedK0 {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital) :
    Nonempty (BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂) ↔
      ∃ α : WithCone (StarProjection.positiveCone (BratteliAFAlgebra B₁)) ≃+o
          WithCone (StarProjection.positiveCone (BratteliAFAlgebra B₂)),
        α (WithCone.toCone _ (k0Unit (BratteliAFAlgebra B₁))) =
          WithCone.toCone _ (k0Unit (BratteliAFAlgebra B₂)) := by
  rw [nonempty_starAlgEquiv_bratteliAF_iff hB₁ hB₂]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨(orderedK0BratteliAFEquiv hB₁).trans
      (φ.trans (orderedK0BratteliAFEquiv hB₂).symm), ?_⟩,
    fun ⟨α, hα⟩ ↦ ⟨(orderedK0BratteliAFEquiv hB₁).symm.trans
      (α.trans (orderedK0BratteliAFEquiv hB₂)), ?_⟩⟩
  · simp only [OrderAddMonoidIso.trans_apply, orderedK0BratteliAFEquiv_k0Unit, hφ]
    rw [← orderedK0BratteliAFEquiv_k0Unit hB₂, OrderAddMonoidIso.symm_apply_apply]
  · simp only [OrderAddMonoidIso.trans_apply]
    rw [← orderedK0BratteliAFEquiv_k0Unit hB₁, OrderAddMonoidIso.symm_apply_apply, hα,
      orderedK0BratteliAFEquiv_k0Unit hB₂]

end UnitalElliott

/-! ### Section 3: Elliott's 1976 Stable Classification Theorem for Bratteli AF $C^*$-Algebras -/

section StableElliott

private abbrev StabStage (B : Order.BratteliDiagram) (n k : ℕ) : Type :=
  MultiMatrixCStar (fun i ↦ k * B.stageDim n i)

private def InducesStabK0 {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup →+o B₂.DimensionGroup) {m k n l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (f : StabStage B₁ m k →⋆ₙₐ[ℂ] StabStage B₂ n l) : Prop :=
  have _ : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
  have _ : NeZero l := ⟨Nat.pos_iff_ne_zero.mp hl⟩
  have _ := neZero_stageDim hB₁ m; have _ := neZero_stageDim hB₂ n
  ∀ g : OrderedK0 (StabStage B₁ m k),
    B₂.stageOrderHom n (orderedK0MultiMatrixIsoPi (fun j ↦ l * B₂.stageDim n j)
        (WithCone.toCone _ (OrderedK0.map f g))) =
      φ (B₁.stageOrderHom m (orderedK0MultiMatrixIsoPi (fun i ↦ k * B₁.stageDim m i)
        (WithCone.toCone _ g)))

private lemma exists_stab_stage_hom_of_iso {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup →+o B₂.DimensionGroup) (m k : ℕ) (hk : 1 ≤ k) (n₀ l₀ : ℕ) :
    ∃ (n l : ℕ) (_ : n₀ ≤ n) (_ : l₀ ≤ l) (hl : 1 ≤ l)
      (f : StabStage B₁ m k →⋆ₙₐ[ℂ] StabStage B₂ n l),
      InducesStabK0 hB₁ hB₂ φ hk hl f := by
  have _ : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
  have _ := neZero_stageDim hB₁ m
  have _ : ∀ i, NeZero (k * B₁.stageDim m i) := fun _ ↦ inferInstance
  obtain ⟨n, l, hn₀n, hl₀l, hl1, β, hβ_comp, hβ_le⟩ :=
    exists_stage_orderHom_lift_stabilized hB₂ (fun i ↦ k * B₁.stageDim m i)
      (φ.comp (B₁.stageOrderHom m)) n₀ l₀
  have _ : NeZero l := ⟨Nat.pos_iff_ne_zero.mp hl1⟩
  have _ := neZero_stageDim hB₂ n
  have _ : ∀ j, NeZero (l * B₂.stageDim n j) := fun _ ↦ inferInstance
  obtain ⟨f, hf⟩ := CStarMatrix.exists_nonUnitalStarAlgHom_of_pi_orderHom_le
    (d₁ := fun i ↦ k * B₁.stageDim m i) (d₂ := fun j ↦ l * B₂.stageDim n j) β hβ_le
  refine ⟨n, l, hn₀n, hl₀l, hl1, f, fun g ↦ ?_⟩
  rw [hf g, ← OrderAddMonoidHom.comp_apply, hβ_comp, OrderAddMonoidHom.comp_apply]

private lemma exists_stab_intertwining_step {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup)
    {m k n l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (f : StabStage B₁ m k →⋆ₙₐ[ℂ] StabStage B₂ n l)
    (hf : InducesStabK0 hB₁ hB₂ (orderIsoToHom φ) hk hl f) (m₀ k₀ : ℕ) :
    ∃ (m' k' : ℕ) (hmm' : m ≤ m') (hkk' : k ≤ k') (_ : m₀ ≤ m') (_ : k₀ ≤ k') (hk'1 : 1 ≤ k')
      (g : StabStage B₂ n l →⋆ₙₐ[ℂ] StabStage B₁ m' k'),
      (∀ x, g (f x) = stabilizedStageConnect B₁ hmm' hkk' x) ∧
        InducesStabK0 hB₂ hB₁ (orderIsoToHom φ.symm) hl hk'1 g := by
  have _ : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩; have _ : NeZero l := ⟨Nat.pos_iff_ne_zero.mp hl⟩
  have _ := neZero_stageDim hB₁ m; have _ := neZero_stageDim hB₂ n
  have _ : ∀ i, NeZero (k * B₁.stageDim m i) := fun _ ↦ inferInstance
  have _ : ∀ j, NeZero (l * B₂.stageDim n j) := fun _ ↦ inferInstance
  obtain ⟨m₁, k', hm₁_le, hk'_le, hk'1, g₀, hg₀⟩ :=
    exists_stab_stage_hom_of_iso hB₂ hB₁ (orderIsoToHom φ.symm) n l hl (max m m₀) (max k k₀)
  have _ : NeZero k' := ⟨Nat.pos_iff_ne_zero.mp hk'1⟩
  have _ := neZero_stageDim hB₁ m₁
  have _ : ∀ i, NeZero (k' * B₁.stageDim m₁ i) := fun _ ↦ inferInstance
  have hmm₁ : m ≤ m₁ := (le_max_left m m₀).trans hm₁_le
  have hm₀m₁ : m₀ ≤ m₁ := (le_max_right m m₀).trans hm₁_le
  have hkk' : k ≤ k' := (le_max_left k k₀).trans hk'_le
  have hk₀k' : k₀ ≤ k' := (le_max_right k k₀).trans hk'_le
  have hmatch : ∀ x : OrderedK0 (StabStage B₁ m k),
      B₁.stageOrderHom m₁ (orderedK0MultiMatrixIsoPi (fun i ↦ k' * B₁.stageDim m₁ i)
          (WithCone.toCone _ (OrderedK0.map (g₀.comp f) x))) =
        B₁.stageOrderHom m₁ (orderedK0MultiMatrixIsoPi (fun i ↦ k' * B₁.stageDim m₁ i)
          (WithCone.toCone _ (OrderedK0.map (stabilizedStageConnect B₁ hmm₁ hkk') x))) := fun x ↦ by
    have hc := orderedK0_map_comp_eq g₀ f (g₀.comp f) (fun _ ↦ rfl)
    rw [show OrderedK0.map (g₀.comp f) x = OrderedK0.map g₀ (OrderedK0.map f x) from
          (DFunLike.congr_fun hc x).symm,
      hg₀ (OrderedK0.map f x), hf x,
      show orderIsoToHom φ.symm (orderIsoToHom φ _) = _ from
        OrderAddMonoidIso.symm_apply_apply φ _,
      orderedK0MultiMatrixIsoPi_map_stabilizedStageConnect hB₁ hmm₁ hkk', stageOrderHom_transMap]
  obtain ⟨m', hm₁m', u, hu⟩ :=
    exists_stabilizedStage_unitary_conj_of_dimensionGroup_eq hB₁
      (g₀.comp f) (stabilizedStageConnect B₁ hmm₁ hkk') hmatch
  have _ := neZero_stageDim hB₁ m'
  have _ : ∀ i, NeZero (k' * B₁.stageDim m' i) := fun _ ↦ inferInstance
  let g : StabStage B₂ n l →⋆ₙₐ[ℂ] StabStage B₁ m' k' :=
    (Unitary.conjStarAlgAut ℂ (StabStage B₁ m' k') u).toStarAlgHom.toNonUnitalStarAlgHom.comp
      ((stabilizedStageConnect B₁ hm₁m' (le_refl k')).comp g₀)
  refine ⟨m', k', hmm₁.trans hm₁m', hkk', hm₀m₁.trans hm₁m', hk₀k', hk'1, g, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hux := hu x
    rw [show stabilizedStageConnect B₁ hm₁m' (le_refl k')
          (stabilizedStageConnect B₁ hmm₁ hkk' x) =
        stabilizedStageConnect B₁ (hmm₁.trans hm₁m') hkk' x from
          DFunLike.congr_fun (stabilizedStageConnect_comp B₁ hmm₁ hm₁m' hkk' (le_refl k')) x] at hux
    exact hux.symm
  · have hconj : OrderedK0.map ((stabilizedStageConnect B₁ hm₁m' (le_refl k')).comp g₀) =
        OrderedK0.map g :=
      CStarMatrix.orderedK0_map_eq_of_unitary_conj u fun _ ↦ rfl
    have hc := orderedK0_map_comp_eq (stabilizedStageConnect B₁ hm₁m' (le_refl k')) g₀
      ((stabilizedStageConnect B₁ hm₁m' (le_refl k')).comp g₀) (fun _ ↦ rfl)
    rw [← DFunLike.congr_fun hconj y,
      show OrderedK0.map ((stabilizedStageConnect B₁ hm₁m' (le_refl k')).comp g₀) y =
        OrderedK0.map (stabilizedStageConnect B₁ hm₁m' (le_refl k')) (OrderedK0.map g₀ y) from
        (DFunLike.congr_fun hc y).symm,
      orderedK0MultiMatrixIsoPi_map_stabilizedStageConnect hB₁ hm₁m' (le_refl k'),
      stageOrderHom_transMap]
    exact hg₀ y

private structure StabStep {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup) where
  a : ℕ
  ka : ℕ
  hka : 1 ≤ ka
  b : ℕ
  kb : ℕ
  hkb : 1 ≤ kb
  f : StabStage B₁ a ka →⋆ₙₐ[ℂ] StabStage B₂ b kb
  hf : InducesStabK0 hB₁ hB₂ (orderIsoToHom φ) hka hkb f

private structure StabTransition {B₁ B₂ : Order.BratteliDiagram}
    {hB₁ : B₁.IsUnital} {hB₂ : B₂.IsUnital}
    {φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup} (s : StabStep hB₁ hB₂ φ) where
  next : StabStep hB₁ hB₂ φ
  ha : s.a < next.a
  hka : s.ka < next.ka
  hb : s.b < next.b
  hkb : s.kb < next.kb
  g : StabStage B₂ s.b s.kb →⋆ₙₐ[ℂ] StabStage B₁ next.a next.ka
  hgf : ∀ x, g (s.f x) = stabilizedStageConnect B₁ ha.le hka.le x
  hfg : ∀ y, next.f (g y) = stabilizedStageConnect B₂ hb.le hkb.le y

private lemma nonempty_stabTransition {B₁ B₂ : Order.BratteliDiagram}
    {hB₁ : B₁.IsUnital} {hB₂ : B₂.IsUnital}
    {φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup}
    (s : StabStep hB₁ hB₂ φ) : Nonempty (StabTransition s) := by
  obtain ⟨a', ka', _, _, ha_gt, hka_gt, hka'1, g, hgf, hg⟩ :=
    exists_stab_intertwining_step hB₁ hB₂ φ s.hka s.hkb s.f s.hf (s.a + 1) (s.ka + 1)
  obtain ⟨b', kb', _, _, hb_gt, hkb_gt, hkb'1, f', hfg, hf'⟩ :=
    exists_stab_intertwining_step hB₂ hB₁ φ.symm s.hkb hka'1 g hg (s.b + 1) (s.kb + 1)
  exact ⟨⟨⟨a', ka', hka'1, b', kb', hkb'1, f', hf'⟩,
    Nat.lt_of_succ_le ha_gt, Nat.lt_of_succ_le hka_gt,
    Nat.lt_of_succ_le hb_gt, Nat.lt_of_succ_le hkb_gt, g, hgf, hfg⟩⟩

private lemma succ_le_of_strict_step_one {s : ℕ → ℕ} (h0 : 1 ≤ s 0)
    (hs : ∀ k, s k < s (k + 1)) : ∀ k, k + 1 ≤ s k
  | 0 => h0
  | k + 1 => Nat.succ_le_of_lt ((succ_le_of_strict_step_one h0 hs k).trans_lt (hs k))

private lemma nonUnitalK0_congr_map_unitalEquiv {D₁ D₂ E₁ E₂ : Type*}
    [CStarAlgebra D₁] [CStarAlgebra D₂] [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra E₂]
    (e : E₁ ≃⋆ₐ[ℂ] E₂) (ι₁ : D₁ →⋆ₙₐ[ℂ] E₁) (ι₂ : D₂ →⋆ₙₐ[ℂ] E₂) (f : D₁ →⋆ₙₐ[ℂ] D₂)
    (hcomm : ∀ x, e (ι₁ x) = ι₂ (f x)) (x : OrderedK0 D₁) :
    NonUnitalK0.congr e (NonUnitalK0.map ι₁ (NonUnitalK0.unitalEquiv D₁ x)) =
      NonUnitalK0.map ι₂ (NonUnitalK0.unitalEquiv D₂ (OrderedK0.map f x)) := by
  have hcomp : (starAlgEquivToNonUnital e).comp ι₁ = ι₂.comp f :=
    NonUnitalStarAlgHom.ext hcomm
  rw [NonUnitalK0.congr_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hcomp,
    NonUnitalK0.map_comp, AddMonoidHom.comp_apply, NonUnitalK0.unitalEquiv_natural]

private lemma nonUnitalK0_congr_stageEmbed {B₁ B₂ : Order.BratteliDiagram}
    (e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B₂))
    {m k n l : ℕ}
    (f : StabStage B₁ m k →⋆ₙₐ[ℂ] StabStage B₂ n l)
    (hcomm : ∀ x, e (stabilizedStageEmbed B₁ m k x) = stabilizedStageEmbed B₂ n l (f x))
    (x₀ : OrderedK0 (StabStage B₁ m k)) :
    NonUnitalK0.congr e (NonUnitalK0.map (stabilizedStageEmbed B₁ m k)
        (NonUnitalK0.unitalEquiv (StabStage B₁ m k) x₀)) =
      NonUnitalK0.map (stabilizedStageEmbed B₂ n l)
        (NonUnitalK0.unitalEquiv (StabStage B₂ n l) (OrderedK0.map f x₀)) :=
  nonUnitalK0_congr_map_unitalEquiv e (stabilizedStageEmbed B₁ m k)
    (stabilizedStageEmbed B₂ n l) f hcomm x₀

private lemma dimensionGroupIsoOfStabilizedEquiv_map_stageEmbed {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B₂))
    {m k n l : ℕ} [NeZero k] [NeZero l]
    [∀ i, NeZero (k * B₁.stageDim m i)] [∀ j, NeZero (l * B₂.stageDim n j)]
    (f : StabStage B₁ m k →⋆ₙₐ[ℂ] StabStage B₂ n l)
    (hcomm : ∀ x, e (stabilizedStageEmbed B₁ m k x) = stabilizedStageEmbed B₂ n l (f x))
    (x₀ : OrderedK0 (StabStage B₁ m k)) :
    dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e
        (B₁.stageOrderHom m
          (orderedK0MultiMatrixIsoPi (fun i ↦ k * B₁.stageDim m i) (WithCone.toCone _ x₀))) =
      B₂.stageOrderHom n
        (orderedK0MultiMatrixIsoPi (fun j ↦ l * B₂.stageDim n j)
          (WithCone.toCone _ (OrderedK0.map f x₀))) :=
  calc dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e
          (B₁.stageOrderHom m
            (orderedK0MultiMatrixIsoPi (fun i ↦ k * B₁.stageDim m i) (WithCone.toCone _ x₀)))
      = dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e
          (stabilizedK0BratteliAFEquiv hB₁ (WithCone.toCone _
            (NonUnitalK0.map (stabilizedStageEmbed B₁ m k)
              (NonUnitalK0.unitalEquiv (StabStage B₁ m k) x₀)))) :=
        congrArg (dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e)
          (stabilizedK0BratteliAFEquiv_map_stabilizedStageEmbed hB₁ m k x₀).symm
    _ = stabilizedK0BratteliAFEquiv hB₂ (WithCone.toCone _
          (NonUnitalK0.congr e (NonUnitalK0.map (stabilizedStageEmbed B₁ m k)
            (NonUnitalK0.unitalEquiv (StabStage B₁ m k) x₀)))) :=
        dimensionGroupIsoOfStabilizedEquiv_apply hB₁ hB₂ e _
    _ = stabilizedK0BratteliAFEquiv hB₂ (WithCone.toCone _
          (NonUnitalK0.map (stabilizedStageEmbed B₂ n l)
            (NonUnitalK0.unitalEquiv (StabStage B₂ n l) (OrderedK0.map f x₀)))) :=
        congrArg (fun g ↦ stabilizedK0BratteliAFEquiv hB₂ (WithCone.toCone _ g))
          (nonUnitalK0_congr_stageEmbed e f hcomm x₀)
    _ = B₂.stageOrderHom n
          (orderedK0MultiMatrixIsoPi (fun j ↦ l * B₂.stageDim n j)
            (WithCone.toCone _ (OrderedK0.map f x₀))) :=
        stabilizedK0BratteliAFEquiv_map_stabilizedStageEmbed hB₂ n l (OrderedK0.map f x₀)

private lemma dimensionGroupIsoOfStabilizedEquiv_eq_of_stages {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup)
    (e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B₂))
    (a ka b kb : ℕ → ℕ) (ha_ge : ∀ t, t ≤ a t) (hka : ∀ t, 1 ≤ ka t) (hkb : ∀ t, 1 ≤ kb t)
    (f : ∀ t, StabStage B₁ (a t) (ka t) →⋆ₙₐ[ℂ] StabStage B₂ (b t) (kb t))
    (hf : ∀ t, InducesStabK0 hB₁ hB₂ (orderIsoToHom φ) (hka t) (hkb t) (f t))
    (hcomm : ∀ t x, e (stabilizedStageEmbed B₁ (a t) (ka t) x) =
      stabilizedStageEmbed B₂ (b t) (kb t) (f t x)) :
    dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e = φ := by
  ext z
  obtain ⟨m, v, hv⟩ := Order.exists_simplicialOf B₁.rank B₁.intMult (WithCone.ofCone B₁.limitCone z)
  have hz : z = B₁.stageOrderHom (a m)
      (Order.simplicialTransMap B₁.rank B₁.intMult m (a m) (ha_ge m) v) :=
    (WithCone.ofCone B₁.limitCone).injective <| by
      rw [Order.ofCone_simplicialOrderHom_apply, Order.simplicialOf_transMap, hv]
  have _ : NeZero (ka m) := ⟨Nat.pos_iff_ne_zero.mp (hka m)⟩
  have _ : NeZero (kb m) := ⟨Nat.pos_iff_ne_zero.mp (hkb m)⟩
  have _ := neZero_stageDim hB₁ (a m); have _ := neZero_stageDim hB₂ (b m)
  have _ : ∀ i, NeZero (ka m * B₁.stageDim (a m) i) := fun _ ↦ inferInstance
  have _ : ∀ j, NeZero (kb m * B₂.stageDim (b m) j) := fun _ ↦ inferInstance
  let x₀ : OrderedK0 (StabStage B₁ (a m) (ka m)) := WithCone.ofCone _
    ((orderedK0MultiMatrixIsoPi (fun i ↦ ka m * B₁.stageDim (a m) i)).symm
      (Order.simplicialTransMap B₁.rank B₁.intMult m (a m) (ha_ge m) v))
  have hx₀ : B₁.stageOrderHom (a m)
      (orderedK0MultiMatrixIsoPi (fun i ↦ ka m * B₁.stageDim (a m) i) (WithCone.toCone _ x₀)) =
      z := by
    simpa only [x₀, WithCone.toCone_ofCone, OrderAddMonoidIso.apply_symm_apply] using hz.symm
  rw [← hx₀]
  exact (dimensionGroupIsoOfStabilizedEquiv_map_stageEmbed hB₁ hB₂ e (f m) (hcomm m) x₀).trans
    (hf m x₀)

/-- **Elliott's 1976 Stable Classification Theorem (lifting form)**: every unscaled ordered group
isomorphism $\varphi : G_{B_1} \simeq_{+o} G_{B_2}$ between unital Bratteli diagrams lifts to a
non-unital $*$-isomorphism
`CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ] CompactStabilization (BratteliAFAlgebra B₂)`
inducing $\varphi$ on stabilized $K_0$. -/
theorem exists_stabilizedEquiv_of_dimensionGroupIso {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (φ : B₁.DimensionGroup ≃+o B₂.DimensionGroup) :
    ∃ e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
        CompactStabilization (BratteliAFAlgebra B₂),
      dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e = φ := by
  obtain ⟨b₀, kb₀, _, _, hkb₀, f₀, hf₀⟩ :=
    exists_stab_stage_hom_of_iso hB₁ hB₂ (orderIsoToHom φ) 0 1 le_rfl 0 1
  let step : ∀ s : StabStep hB₁ hB₂ φ, StabTransition s :=
    fun s ↦ Classical.choice (nonempty_stabTransition s)
  let seq : ℕ → StabStep hB₁ hB₂ φ :=
    Nat.rec ⟨0, 1, le_rfl, b₀, kb₀, hkb₀, f₀, hf₀⟩ fun _ s ↦ (step s).next
  let a (t : ℕ) := (seq t).a; let ka (t : ℕ) := (seq t).ka
  let b (t : ℕ) := (seq t).b; let kb (t : ℕ) := (seq t).kb
  let f (t : ℕ) := (seq t).f; let g (t : ℕ) := (step (seq t)).g
  have ha_lt (t : ℕ) : a t < a (t + 1) := (step (seq t)).ha
  have hka_lt (t : ℕ) : ka t < ka (t + 1) := (step (seq t)).hka
  have hb_lt (t : ℕ) : b t < b (t + 1) := (step (seq t)).hb
  have hkb_lt (t : ℕ) : kb t < kb (t + 1) := (step (seq t)).hkb
  have ha_ge := id_le_of_strict_step ha_lt
  have hka_ge := succ_le_of_strict_step_one (seq 0).hka hka_lt
  have hb_ge := id_le_of_strict_step hb_lt
  have hkb_ge := succ_le_of_strict_step_one (seq 0).hkb hkb_lt
  have ha_le {i j} (hij : i ≤ j) : a i ≤ a j := mono_of_strict_step ha_lt hij
  have hka_le {i j} (hij : i ≤ j) : ka i ≤ ka j := mono_of_strict_step hka_lt hij
  have hb_le {i j} (hij : i ≤ j) : b i ≤ b j := mono_of_strict_step hb_lt hij
  have hkb_le {i j} (hij : i ≤ j) : kb i ≤ kb j := mono_of_strict_step hkb_lt hij
  have hgf (t : ℕ) := (step (seq t)).hgf; have hfg (t : ℕ) := (step (seq t)).hfg
  have hf_comm : ∀ {i j : ℕ} (hij : i ≤ j) (x : StabStage B₁ (a i) (ka i)),
      f j (stabilizedStageConnect B₁ (ha_le hij) (hka_le hij) x) =
        stabilizedStageConnect B₂ (hb_le hij) (hkb_le hij) (f i x) := by
    intro i j hij x
    induction j, hij using Nat.le_induction with
    | base => simp [stabilizedStageConnect_refl]
    | succ t hit ih =>
      rw [← DFunLike.congr_fun
          (stabilizedStageConnect_comp B₁ (ha_le hit) (ha_lt t).le (hka_le hit) (hka_lt t).le) x,
        NonUnitalStarAlgHom.comp_apply,
        ← hgf t (stabilizedStageConnect B₁ (ha_le hit) (hka_le hit) x), hfg t, ih]
      exact DFunLike.congr_fun
        (stabilizedStageConnect_comp B₂ (hb_le hit) (hb_lt t).le (hkb_le hit) (hkb_lt t).le) (f i x)
  have hg_comm : ∀ {i j : ℕ} (hij : i ≤ j) (y : StabStage B₂ (b i) (kb i)),
      g j (stabilizedStageConnect B₂ (hb_le hij) (hkb_le hij) y) =
        stabilizedStageConnect B₁ (ha_le (Nat.succ_le_succ hij)) (hka_le (Nat.succ_le_succ hij))
          (g i y) := by
    intro i j hij y
    induction j, hij using Nat.le_induction with
    | base => simp [stabilizedStageConnect_refl]
    | succ t hit ih =>
      rw [← DFunLike.congr_fun
          (stabilizedStageConnect_comp B₂ (hb_le hit) (hb_lt t).le (hkb_le hit) (hkb_lt t).le) y,
        NonUnitalStarAlgHom.comp_apply,
        ← hfg t (stabilizedStageConnect B₂ (hb_le hit) (hkb_le hit) y), hgf (t + 1), ih]
      exact DFunLike.congr_fun
        (stabilizedStageConnect_comp B₁ (ha_le (Nat.succ_le_succ hit)) (ha_lt (t + 1)).le
          (hka_le (Nat.succ_le_succ hit)) (hka_lt (t + 1)).le) (g i y)
  have h1a (n k : ℕ) : n ≤ a (max n k) := (le_max_left n k).trans (ha_ge (max n k))
  have h1k (n k : ℕ) : k ≤ ka (max n k) :=
    (le_max_right n k).trans ((Nat.le_succ _).trans (hka_ge (max n k)))
  have h2b (n k : ℕ) : n ≤ b (max n k) := (le_max_left n k).trans (hb_ge (max n k))
  have h2k (n k : ℕ) : k ≤ kb (max n k) :=
    (le_max_right n k).trans ((Nat.le_succ _).trans (hkb_ge (max n k)))
  let φStage (n k : ℕ) : StabStage B₁ n k →⋆ₙₐ[ℂ] CompactStabilization (BratteliAFAlgebra B₂) :=
    ((stabilizedStageEmbed B₂ (b (max n k)) (kb (max n k))).comp (f (max n k))).comp
      (stabilizedStageConnect B₁ (h1a n k) (h1k n k))
  have hφStage : ∀ ⦃m n k l : ℕ⦄ (hmn : m ≤ n) (hkl : k ≤ l) (x : StabStage B₁ m k),
      φStage n l (stabilizedStageConnect B₁ hmn hkl x) = φStage m k x := fun m n k l hmn hkl x ↦ by
    have hmax : max m k ≤ max n l := max_le_max hmn hkl
    dsimp only [φStage, NonUnitalStarAlgHom.comp_apply]
    rw [show stabilizedStageConnect B₁ (h1a n l) (h1k n l) (stabilizedStageConnect B₁ hmn hkl x) =
        stabilizedStageConnect B₁ (ha_le hmax) (hka_le hmax)
          (stabilizedStageConnect B₁ (h1a m k) (h1k m k) x) from
      (DFunLike.congr_fun (stabilizedStageConnect_comp B₁ hmn (h1a n l) hkl (h1k n l)) x).trans
        (DFunLike.congr_fun (stabilizedStageConnect_comp B₁ (h1a m k) (ha_le hmax)
          (h1k m k) (hka_le hmax)) x).symm,
      hf_comm hmax, stabilizedStageEmbed_stabilizedStageConnect]
  let ψStage (n k : ℕ) : StabStage B₂ n k →⋆ₙₐ[ℂ] CompactStabilization (BratteliAFAlgebra B₁) :=
    ((stabilizedStageEmbed B₁ (a (max n k + 1)) (ka (max n k + 1))).comp (g (max n k))).comp
      (stabilizedStageConnect B₂ (h2b n k) (h2k n k))
  have hψStage : ∀ ⦃m n k l : ℕ⦄ (hmn : m ≤ n) (hkl : k ≤ l) (y : StabStage B₂ m k),
      ψStage n l (stabilizedStageConnect B₂ hmn hkl y) = ψStage m k y := fun m n k l hmn hkl y ↦ by
    have hmax : max m k ≤ max n l := max_le_max hmn hkl
    dsimp only [ψStage, NonUnitalStarAlgHom.comp_apply]
    rw [show stabilizedStageConnect B₂ (h2b n l) (h2k n l) (stabilizedStageConnect B₂ hmn hkl y) =
        stabilizedStageConnect B₂ (hb_le hmax) (hkb_le hmax)
          (stabilizedStageConnect B₂ (h2b m k) (h2k m k) y) from
      (DFunLike.congr_fun (stabilizedStageConnect_comp B₂ hmn (h2b n l) hkl (h2k n l)) y).trans
        (DFunLike.congr_fun (stabilizedStageConnect_comp B₂ (h2b m k) (hb_le hmax)
          (h2k m k) (hkb_le hmax)) y).symm,
      hg_comm hmax, stabilizedStageEmbed_stabilizedStageConnect]
  let Φ := stabilizedStageLift B₁ φStage hφStage; let Ψ := stabilizedStageLift B₂ ψStage hψStage
  have hΦ_stage (t : ℕ) (x : StabStage B₁ (a t) (ka t)) :
      Φ (stabilizedStageEmbed B₁ (a t) (ka t) x) =
        stabilizedStageEmbed B₂ (b t) (kb t) (f t x) := by
    rw [stabilizedStageLift_stabilizedStageEmbed]
    have htT : t ≤ max (a t) (ka t) := (ha_ge t).trans (le_max_left _ _)
    dsimp only [φStage, NonUnitalStarAlgHom.comp_apply]
    rw [hf_comm htT, stabilizedStageEmbed_stabilizedStageConnect]
  have hΨ_stage (t : ℕ) (y : StabStage B₂ (b t) (kb t)) :
      Ψ (stabilizedStageEmbed B₂ (b t) (kb t) y) =
        stabilizedStageEmbed B₁ (a (t + 1)) (ka (t + 1)) (g t y) := by
    rw [stabilizedStageLift_stabilizedStageEmbed]
    have htT : t ≤ max (b t) (kb t) := (hb_ge t).trans (le_max_left _ _)
    dsimp only [ψStage, NonUnitalStarAlgHom.comp_apply]
    rw [hg_comm htT y, stabilizedStageEmbed_stabilizedStageConnect]
  have hΨΦ : Ψ.comp Φ = NonUnitalStarAlgHom.id ℂ (CompactStabilization (BratteliAFAlgebra B₁)) :=
    compactStabilization_bratteliAF_hom_ext fun n x ↦ by
      change Ψ (Φ (stabilizedStageEmbed B₁ n (n + 1) x)) = stabilizedStageEmbed B₁ n (n + 1) x
      rw [← stabilizedStageEmbed_stabilizedStageConnect B₁ (ha_ge n) (hka_ge n) x,
        hΦ_stage n, hΨ_stage n, hgf n, stabilizedStageEmbed_stabilizedStageConnect,
        stabilizedStageEmbed_stabilizedStageConnect]
  have hΦΨ : Φ.comp Ψ = NonUnitalStarAlgHom.id ℂ (CompactStabilization (BratteliAFAlgebra B₂)) :=
    compactStabilization_bratteliAF_hom_ext fun n y ↦ by
      change Φ (Ψ (stabilizedStageEmbed B₂ n (n + 1) y)) = stabilizedStageEmbed B₂ n (n + 1) y
      rw [← stabilizedStageEmbed_stabilizedStageConnect B₂ (hb_ge n) (hkb_ge n) y,
        hΨ_stage n, hΦ_stage (n + 1), hfg n, stabilizedStageEmbed_stabilizedStageConnect,
        stabilizedStageEmbed_stabilizedStageConnect]
  let e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B₂) :=
    { toFun := Φ, invFun := Ψ, left_inv := DFunLike.congr_fun hΨΦ,
      right_inv := DFunLike.congr_fun hΦΨ, map_mul' := map_mul Φ, map_add' := map_add Φ,
      map_smul' := map_smul Φ, map_star' := map_star Φ }
  exact ⟨e, dimensionGroupIsoOfStabilizedEquiv_eq_of_stages hB₁ hB₂ φ e a ka b kb ha_ge
    (fun t ↦ (seq t).hka) (fun t ↦ (seq t).hkb) f (fun t ↦ (seq t).hf) hΦ_stage⟩

/-- **Elliott's 1976 Stable Classification Theorem (dimension-group form)**: the compact
stabilizations of two unital Bratteli AF $C^*$-algebras are $*$-isomorphic iff their dimension
groups are order-isomorphic (without fixing the order unit). -/
theorem nonempty_stabilizedEquiv_bratteliAF_iff {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital) :
    Nonempty (CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
        CompactStabilization (BratteliAFAlgebra B₂)) ↔
      Nonempty (B₁.DimensionGroup ≃+o B₂.DimensionGroup) :=
  ⟨fun ⟨e⟩ ↦ ⟨dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e⟩,
   fun ⟨φ⟩ ↦ let ⟨e, _⟩ := exists_stabilizedEquiv_of_dimensionGroupIso hB₁ hB₂ φ; ⟨e⟩⟩

/-- **Elliott's 1976 Stable Classification Theorem ($K_0$ form)**: the compact stabilizations of
two unital Bratteli AF $C^*$-algebras are $*$-isomorphic iff their ordered $K_0$-groups are
isomorphic. -/
theorem nonempty_stabilizedEquiv_bratteliAF_iff_orderedK0 {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital) :
    Nonempty (CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
        CompactStabilization (BratteliAFAlgebra B₂)) ↔
      Nonempty (WithCone (StarProjection.positiveCone (BratteliAFAlgebra B₁)) ≃+o
        WithCone (StarProjection.positiveCone (BratteliAFAlgebra B₂))) := by
  rw [nonempty_stabilizedEquiv_bratteliAF_iff hB₁ hB₂]
  exact ⟨fun ⟨φ⟩ ↦ ⟨(orderedK0BratteliAFEquiv hB₁).trans
      (φ.trans (orderedK0BratteliAFEquiv hB₂).symm)⟩,
    fun ⟨α⟩ ↦ ⟨(orderedK0BratteliAFEquiv hB₁).symm.trans
      (α.trans (orderedK0BratteliAFEquiv hB₂))⟩⟩

end StableElliott

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses and Separation Examples -/

section ConcreteWitnesses

/-- Rank-$1$ dyadic CAR Bratteli diagram with initial size $2$: stages
$\mathrm{M}_{2^{k+1}}(\mathbb{C})$ and multiplicity matrices $[2]$. -/
def carTwoBratteli : Order.BratteliDiagram where
  rank _ := 1; mult _ := Matrix.of fun _ _ ↦ 2; initDim _ := 2

/-- Every stage of `carTwoBratteli` has rank `1`. -/
@[simp] theorem carTwoBratteli_rank (k : ℕ) : carTwoBratteli.rank k = 1 := by rfl

/-- Every multiplicity matrix of `carTwoBratteli` is the `1 × 1` matrix `[2]`. -/
@[simp] theorem carTwoBratteli_mult (k : ℕ) (i j) : carTwoBratteli.mult k i j = 2 := by rfl

/-- Initial dimension vector of `carTwoBratteli` is `(2)`. -/
@[simp] theorem carTwoBratteli_initDim (i) : carTwoBratteli.initDim i = 2 := by rfl

/-- `carTwoBratteli` is unital. -/
theorem isUnital_carTwoBratteli : carTwoBratteli.IsUnital :=
  ⟨fun _ ↦ show 1 ≤ 2 by decide, fun _ _ ↦ ⟨⟨0, Nat.zero_lt_one⟩, show 1 ≤ 2 by decide⟩⟩

/-- `BratteliAFAlgebra carTwoBratteli` is nontrivial. -/
instance instNontrivialCarTwoAFAlgebra : Nontrivial (BratteliAFAlgebra carTwoBratteli) :=
  nontrivial_bratteliAFAlgebra_of_isUnital isUnital_carTwoBratteli fun _ ↦ Nat.zero_lt_one

/-- Positive unital classification witness: `Order.stationaryAllOnesBratteli` (stage rank $2$) and
`carTwoBratteli` (stage rank $1$) have unitally $*$-isomorphic AF $C^*$-algebras despite having
distinct stage ranks. -/
theorem nonempty_starAlgEquiv_stationaryAllOnes_carTwo :
    Nontrivial (BratteliAFAlgebra Order.stationaryAllOnesBratteli) ∧
      Nontrivial (BratteliAFAlgebra carTwoBratteli) ∧
      Nonempty (BratteliAFAlgebra Order.stationaryAllOnesBratteli ≃⋆ₐ[ℂ]
        BratteliAFAlgebra carTwoBratteli) := by
  refine ⟨inferInstance, inferInstance,
    (nonempty_starAlgEquiv_bratteliAF_iff Order.isUnital_stationaryAllOnesBratteli
      isUnital_carTwoBratteli).mpr ?_⟩
  let sumLin (k : ℕ) : (Fin (Order.stationaryAllOnesBratteli.rank k) → ℤ) →ₗ[ℤ]
      (Fin (carTwoBratteli.rank k) → ℤ) :=
    { toFun := fun v _ ↦ v (0 : Fin 2) + v (1 : Fin 2)
      map_add' := fun a b ↦ funext fun _ ↦ by
        change (a (0 : Fin 2) + b (0 : Fin 2)) + (a (1 : Fin 2) + b (1 : Fin 2)) =
          (a (0 : Fin 2) + a (1 : Fin 2)) + (b (0 : Fin 2) + b (1 : Fin 2))
        ring
      map_smul' := fun c a ↦ funext fun _ ↦ by
        change c * a (0 : Fin 2) + c * a (1 : Fin 2) = c * (a (0 : Fin 2) + a (1 : Fin 2))
        ring }
  let fStage (k : ℕ) :=
    (Order.simplicialOf carTwoBratteli.rank carTwoBratteli.intMult k).comp (sumLin k)
  have hf_compat : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j)
      (v : Fin (Order.stationaryAllOnesBratteli.rank i) → ℤ),
      fStage j (Order.simplicialTransMap Order.stationaryAllOnesBratteli.rank
        Order.stationaryAllOnesBratteli.intMult i j hij v) = fStage i v := fun i j hij v ↦ by
    induction j, hij using Nat.le_induction with
    | base =>
      rw [Order.simplicialTransMap_apply, Order.simplicialTransMatrix_self, Matrix.one_mulVec]
    | succ k hik ih =>
      rw [Order.simplicialTransMap_apply, Order.simplicialTransMatrix_succ_of_le _ _ hik,
        ← Matrix.mulVec_mulVec, ← Order.simplicialTransMap_apply, ← ih]
      set w := Order.simplicialTransMap Order.stationaryAllOnesBratteli.rank
        Order.stationaryAllOnesBratteli.intMult i k hik v
      change Order.simplicialOf carTwoBratteli.rank carTwoBratteli.intMult (k + 1) _ =
        Order.simplicialOf carTwoBratteli.rank carTwoBratteli.intMult k _
      rw [← Order.simplicialOf_step carTwoBratteli.rank carTwoBratteli.intMult k]
      congr 1; ext a; fin_cases a
      change (∑ b : Fin 2, (1 : ℤ) * w b) + (∑ b : Fin 2, (1 : ℤ) * w b) =
        ∑ _ : Fin 1, (2 : ℤ) * (w (0 : Fin 2) + w (1 : Fin 2))
      rw [Fin.sum_univ_two, Fin.sum_univ_one]; ring
  let fwd : Order.stationaryAllOnesBratteli.LimitGroup →ₗ[ℤ] carTwoBratteli.LimitGroup :=
    DirectLimit.Module.lift ℤ ℕ _ _ fStage hf_compat
  let diagLin (k : ℕ) : (Fin (carTwoBratteli.rank k) → ℤ) →ₗ[ℤ]
      (Fin (Order.stationaryAllOnesBratteli.rank (k + 1)) → ℤ) :=
    { toFun := fun v _ ↦ v (0 : Fin 1), map_add' := fun _ _ ↦ funext fun _ ↦ rfl,
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  let gStage (k : ℕ) :=
    (Order.simplicialOf Order.stationaryAllOnesBratteli.rank
      Order.stationaryAllOnesBratteli.intMult (k + 1)).comp (diagLin k)
  have hg_compat : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (v : Fin (carTwoBratteli.rank i) → ℤ),
      gStage j (Order.simplicialTransMap carTwoBratteli.rank carTwoBratteli.intMult i j hij v) =
        gStage i v := fun i j hij v ↦ by
    induction j, hij using Nat.le_induction with
    | base => rw [Order.simplicialTransMap_apply]; simp
    | succ k hik ih =>
      rw [Order.simplicialTransMap_apply, Order.simplicialTransMatrix_succ_of_le _ _ hik,
        ← Matrix.mulVec_mulVec, ← Order.simplicialTransMap_apply, ← ih]
      set w := Order.simplicialTransMap carTwoBratteli.rank carTwoBratteli.intMult i k hik v
      change Order.simplicialOf Order.stationaryAllOnesBratteli.rank
          Order.stationaryAllOnesBratteli.intMult (k + 2) _ =
        Order.simplicialOf Order.stationaryAllOnesBratteli.rank
          Order.stationaryAllOnesBratteli.intMult (k + 1) _
      rw [← Order.simplicialOf_step Order.stationaryAllOnesBratteli.rank
        Order.stationaryAllOnesBratteli.intMult (k + 1)]
      congr 1; ext a; fin_cases a <;>
        · change (∑ _ : Fin 1, (2 : ℤ) * w (0 : Fin 1)) = ∑ _ : Fin 2, (1 : ℤ) * w (0 : Fin 1)
          rw [Fin.sum_univ_one, Fin.sum_univ_two]; ring
  let bwd : carTwoBratteli.LimitGroup →ₗ[ℤ] Order.stationaryAllOnesBratteli.LimitGroup :=
    DirectLimit.Module.lift ℤ ℕ _ _ gStage hg_compat
  have hfwd_of (k : ℕ) (v : Fin (Order.stationaryAllOnesBratteli.rank k) → ℤ) :
      fwd (Order.simplicialOf _ _ k v) = fStage k v := by
    rw [Order.simplicialOf_def]; exact DirectLimit.Module.lift_of _ _ _
  have hbwd_of (k : ℕ) (v : Fin (carTwoBratteli.rank k) → ℤ) :
      bwd (Order.simplicialOf _ _ k v) = gStage k v := by
    rw [Order.simplicialOf_def]; exact DirectLimit.Module.lift_of _ _ _
  have hleft : ∀ x, bwd (fwd x) = x := fun x ↦ by
    obtain ⟨k, v, rfl⟩ := Order.exists_simplicialOf _ _ x
    rw [hfwd_of, show bwd (fStage k v) = gStage k (sumLin k v) from hbwd_of k (sumLin k v)]
    change Order.simplicialOf Order.stationaryAllOnesBratteli.rank
        Order.stationaryAllOnesBratteli.intMult (k + 1) _ = _
    rw [← Order.simplicialOf_step Order.stationaryAllOnesBratteli.rank
      Order.stationaryAllOnesBratteli.intMult k v]
    congr 1; ext a; fin_cases a <;>
      · change v (0 : Fin 2) + v (1 : Fin 2) = ∑ b : Fin 2, (1 : ℤ) * v b
        rw [Fin.sum_univ_two]; ring
  have hright : ∀ y, fwd (bwd y) = y := fun y ↦ by
    obtain ⟨k, v, rfl⟩ := Order.exists_simplicialOf _ _ y
    rw [hbwd_of, show fwd (gStage k v) = fStage (k + 1) (diagLin k v) from hfwd_of (k + 1) _]
    change Order.simplicialOf carTwoBratteli.rank carTwoBratteli.intMult (k + 1) _ = _
    rw [← Order.simplicialOf_step carTwoBratteli.rank carTwoBratteli.intMult k v]
    congr 1; ext a; fin_cases a
    change v (0 : Fin 1) + v (0 : Fin 1) = ∑ _ : Fin 1, (2 : ℤ) * v (0 : Fin 1)
    rw [Fin.sum_univ_one]; ring
  let eAdd : Order.stationaryAllOnesBratteli.LimitGroup ≃+ carTwoBratteli.LimitGroup :=
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright, map_add' := map_add fwd }
  have hcone : ∀ x,
      eAdd x ∈ carTwoBratteli.limitCone ↔ x ∈ Order.stationaryAllOnesBratteli.limitCone := by
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨k, v, hv, hkv⟩ := Order.mem_simplicialLimitCone_iff.mp hx
      have hx' : x = bwd (Order.simplicialOf carTwoBratteli.rank carTwoBratteli.intMult k v) := by
        rw [hkv]; exact (hleft x).symm
      rw [hx', hbwd_of]
      exact Order.mem_simplicialLimitCone_iff.mpr
        ⟨k + 1, fun _ ↦ v (0 : Fin 1), fun _ ↦ hv (0 : Fin 1), rfl⟩
    · obtain ⟨k, v, hv, rfl⟩ := Order.mem_simplicialLimitCone_iff.mp hx
      change fwd (Order.simplicialOf _ _ k v) ∈ carTwoBratteli.limitCone; rw [hfwd_of]
      exact Order.mem_simplicialLimitCone_iff.mpr
        ⟨k, fun _ ↦ v (0 : Fin 2) + v (1 : Fin 2),
          fun _ ↦ add_nonneg (hv (0 : Fin 2)) (hv (1 : Fin 2)), rfl⟩
  refine ⟨WithCone.orderAddMonoidIsoMk eAdd hcone, ?_⟩
  apply (WithCone.ofCone carTwoBratteli.limitCone).injective
  change fwd (Order.simplicialOf _ _ 0 Order.stationaryAllOnesBratteli.intInitDim) =
    Order.simplicialOf _ _ 0 carTwoBratteli.intInitDim
  rw [hfwd_of]
  exact congrArg (Order.simplicialOf carTwoBratteli.rank carTwoBratteli.intMult 0)
    (funext fun a ↦ by fin_cases a; rfl)

/-- Rank-$1$ triadic UHF Bratteli diagram with initial size $d_0$: stages
$\mathrm{M}_{d_0 \cdot 3^k}(\mathbb{C})$ and multiplicity matrices $[3]$. -/
def triadicBratteli (d₀ : ℕ) : Order.BratteliDiagram where
  rank _ := 1; mult _ := Matrix.of fun _ _ ↦ 3; initDim _ := d₀

/-- Every stage of `triadicBratteli d₀` has rank `1`. -/
@[simp] theorem triadicBratteli_rank (d₀ k : ℕ) : (triadicBratteli d₀).rank k = 1 := by rfl

/-- Every multiplicity matrix of `triadicBratteli d₀` is the `1 × 1` matrix `[3]`. -/
@[simp] theorem triadicBratteli_mult (d₀ k : ℕ) (i j) : (triadicBratteli d₀).mult k i j = 3 := by
  rfl

/-- Initial dimension vector of `triadicBratteli d₀` is `(d₀)`. -/
@[simp] theorem triadicBratteli_initDim (d₀ : ℕ) (i) : (triadicBratteli d₀).initDim i = d₀ := by
  rfl

/-- `triadicBratteli d₀` is unital whenever `1 ≤ d₀`. -/
theorem isUnital_triadicBratteli {d₀ : ℕ} (hd₀ : 1 ≤ d₀) : (triadicBratteli d₀).IsUnital :=
  ⟨fun _ ↦ hd₀, fun _ _ ↦ ⟨⟨0, Nat.zero_lt_one⟩, show 1 ≤ 3 by decide⟩⟩

/-- `BratteliAFAlgebra (triadicBratteli d₀)` is nontrivial whenever `1 ≤ d₀`. -/
theorem nontrivial_triadicBratteliAF {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    Nontrivial (BratteliAFAlgebra (triadicBratteli d₀)) :=
  nontrivial_bratteliAFAlgebra_of_isUnital (isUnital_triadicBratteli hd₀) fun _ ↦ Nat.zero_lt_one

private lemma triadicBratteli_transMap (d₀ : ℕ) {i j : ℕ} (hij : i ≤ j)
    (v : Fin ((triadicBratteli d₀).rank i) → ℤ) :
    Order.simplicialTransMap (triadicBratteli d₀).rank (triadicBratteli d₀).intMult i j hij v
        (0 : Fin 1) =
      (3 : ℤ) ^ (j - i) * v (0 : Fin 1) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    rw [Order.simplicialTransMap_apply, Order.simplicialTransMatrix_succ_of_le _ _ hik,
      ← Matrix.mulVec_mulVec, ← Order.simplicialTransMap_apply]
    change (∑ _ : Fin 1, (3 : ℤ) *
        Order.simplicialTransMap (triadicBratteli d₀).rank (triadicBratteli d₀).intMult i k hik v
          (0 : Fin 1)) = _
    rw [Fin.sum_univ_one, ih, Nat.succ_sub hik, pow_succ', mul_assoc]

/-- **Stable-without-unital separation witness**: `triadicBratteli 1` ($\mathrm{M}_{3^\infty}$)
and `triadicBratteli 2` ($\mathrm{M}_2(\mathrm{M}_{3^\infty})$) are nontrivial unital AF
$C^*$-algebras whose compact stabilizations are $*$-isomorphic, yet they are NOT unitally
$*$-isomorphic because $2$ is not a unit in $\mathbb{Z}[1/3]$. -/
theorem triadic_stable_not_unital_witness :
    Nontrivial (BratteliAFAlgebra (triadicBratteli 1)) ∧
      Nontrivial (BratteliAFAlgebra (triadicBratteli 2)) ∧
      Nonempty (CompactStabilization (BratteliAFAlgebra (triadicBratteli 1)) ≃⋆ₐ[ℂ]
        CompactStabilization (BratteliAFAlgebra (triadicBratteli 2))) ∧
      IsEmpty (BratteliAFAlgebra (triadicBratteli 1) ≃⋆ₐ[ℂ]
        BratteliAFAlgebra (triadicBratteli 2)) := by
  have h1 : (triadicBratteli 1).IsUnital := isUnital_triadicBratteli le_rfl
  have h2 : (triadicBratteli 2).IsUnital := isUnital_triadicBratteli (by decide)
  let ι : (triadicBratteli 1).DimensionGroup ≃+o (triadicBratteli 2).DimensionGroup :=
    OrderAddMonoidIso.refl _
  refine ⟨nontrivial_triadicBratteliAF le_rfl, nontrivial_triadicBratteliAF (by decide),
    (nonempty_stabilizedEquiv_bratteliAF_iff h1 h2).mpr ⟨ι⟩, ⟨fun e ↦ ?_⟩⟩
  let φ := dimensionGroupIsoOfStarAlgEquiv h1 h2 e
  have hφ : φ (triadicBratteli 1).orderUnit = (triadicBratteli 2).orderUnit :=
    dimensionGroupIsoOfStarAlgEquiv_orderUnit h1 h2 e
  have h2u : (triadicBratteli 2).orderUnit = (2 : ℕ) • ι (triadicBratteli 1).orderUnit := by
    apply (WithCone.ofCone (triadicBratteli 2).limitCone).injective
    change Order.simplicialOf (triadicBratteli 1).rank (triadicBratteli 1).intMult 0 (fun _ ↦ 2) =
      (2 : ℕ) • Order.simplicialOf (triadicBratteli 1).rank (triadicBratteli 1).intMult 0
        (fun _ ↦ 1)
    rw [← map_nsmul]; congr 1
  let x : (triadicBratteli 1).DimensionGroup := φ.symm (ι (triadicBratteli 1).orderUnit)
  have h2x : (2 : ℕ) • x = (triadicBratteli 1).orderUnit := by
    apply φ.injective
    change φ ((2 : ℕ) • x) = φ (triadicBratteli 1).orderUnit
    rw [map_nsmul, OrderAddMonoidIso.apply_symm_apply, hφ, h2u]
  obtain ⟨k, v, hv⟩ :=
    Order.exists_simplicialOf _ _ (WithCone.ofCone (triadicBratteli 1).limitCone x)
  have hstage : (triadicBratteli 1).stageOrderHom k ((2 : ℕ) • v) =
      (triadicBratteli 1).stageOrderHom 0 (fun _ ↦ 1) := by
    apply (WithCone.ofCone (triadicBratteli 1).limitCone).injective
    rw [Order.ofCone_simplicialOrderHom_apply, map_nsmul, ← hv]
    exact congrArg (WithCone.ofCone (triadicBratteli 1).limitCone) h2x
  obtain ⟨m, hkm, h0m, hm⟩ :=
    exists_eq_simplicialTransMap_of_stageOrderHom_eq (triadicBratteli 1) hstage
  have h0 := congrFun hm (0 : Fin 1)
  rw [triadicBratteli_transMap 1 hkm, triadicBratteli_transMap 1 h0m] at h0
  simp only [Nat.sub_zero, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at h0
  change (3 : ℤ) ^ (m - k) * (2 * v (0 : Fin 1)) = (3 : ℤ) ^ m at h0
  have hmod : ∀ t : ℕ, ((3 : ℤ) ^ t) % 2 = 1 := fun t ↦ by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hdvd : (2 : ℤ) ∣ (3 : ℤ) ^ m := ⟨(3 : ℤ) ^ (m - k) * v (0 : Fin 1), by linarith⟩
  have hmod0 : ((3 : ℤ) ^ m) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
  have hmod1 : ((3 : ℤ) ^ m) % 2 = 1 := hmod m
  omega

private lemma isOrderUnit_map_of_iso {G₁ G₂ : Type*} [AddCommGroup G₁] [PartialOrder G₁]
    [AddCommGroup G₂] [PartialOrder G₂] [IsOrderedAddMonoid G₂]
    (φ : G₁ ≃+o G₂) {u : G₁} (hu : Order.IsOrderUnit u) : Order.IsOrderUnit (φ u) := by
  refine Order.IsOrderUnit.of_forall_exists_le_nsmul
    (by simpa only [map_zero] using OrderHomClass.mono φ hu.nonneg) fun y ↦ ?_
  obtain ⟨n, -, hhi⟩ := hu.exists_neg_nsmul_le_and_le_nsmul (φ.symm y)
  refine ⟨n, ?_⟩
  have hle := OrderHomClass.mono φ hhi
  rwa [OrderAddMonoidIso.apply_symm_apply, map_nsmul] at hle

/-- **Negative stable separation witness**: `Order.stationaryAllOnesBratteli` and
`Order.decoupledDyadicBratteli` are NOT stably isomorphic (their dimension groups cannot be
order-isomorphic because the former is order-unit simple while the latter has a strictly positive
non-order-unit). -/
theorem isEmpty_stabilizedEquiv_stationaryAllOnes_decoupledDyadic :
    IsEmpty (CompactStabilization (BratteliAFAlgebra Order.stationaryAllOnesBratteli) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra Order.decoupledDyadicBratteli)) := by
  refine ⟨fun e ↦ ?_⟩
  let φ := dimensionGroupIsoOfStabilizedEquiv Order.isUnital_stationaryAllOnesBratteli
    Order.isUnital_decoupledDyadicBratteli e
  obtain ⟨hpos, hnot⟩ := Order.pos_and_not_isOrderUnit_decoupledDyadicBratteli
  set e₀ := Order.decoupledDyadicBratteli.stageOrderHom 0
    (Pi.single (⟨0, Nat.zero_lt_two⟩ : Fin (Order.decoupledDyadicBratteli.rank 0)) 1)
  have hg_pos : (0 : Order.stationaryAllOnesBratteli.DimensionGroup) < φ.symm e₀ :=
    lt_of_le_of_ne (by simpa only [map_zero] using OrderHomClass.mono φ.symm hpos.le)
      fun h ↦ hpos.ne (φ.symm.injective (by change φ.symm 0 = φ.symm e₀; rwa [map_zero]))
  have hg_unit : Order.IsOrderUnit (φ.symm e₀) :=
    Order.stationaryAllOnesBratteli.isOrderUnit_of_pos Order.isUnital_stationaryAllOnesBratteli
      Order.isPrimitive_stationaryAllOnesBratteli hg_pos
  have he₀_unit : Order.IsOrderUnit e₀ := by
    simpa only [OrderAddMonoidIso.apply_symm_apply] using isOrderUnit_map_of_iso φ hg_unit
  exact hnot he₀_unit

/-- **Negative unital separation witness**: `BratteliAFAlgebra Order.stationaryAllOnesBratteli` and
`BratteliAFAlgebra Order.decoupledDyadicBratteli` are not unitally $*$-isomorphic. -/
theorem isEmpty_starAlgEquiv_stationaryAllOnes_decoupledDyadic :
    IsEmpty (BratteliAFAlgebra Order.stationaryAllOnesBratteli ≃⋆ₐ[ℂ]
      BratteliAFAlgebra Order.decoupledDyadicBratteli) := by
  refine ⟨fun e ↦ ?_⟩
  let φ := dimensionGroupIsoOfStarAlgEquiv Order.isUnital_stationaryAllOnesBratteli
    Order.isUnital_decoupledDyadicBratteli e
  obtain ⟨es, _⟩ := exists_stabilizedEquiv_of_dimensionGroupIso
    Order.isUnital_stationaryAllOnesBratteli Order.isUnital_decoupledDyadicBratteli φ
  exact isEmpty_stabilizedEquiv_stationaryAllOnes_decoupledDyadic.false es

end ConcreteWitnesses
end CStarAlgebra
