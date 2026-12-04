module

public import PaperLib.Topology.BorsukUlam.TopologicalJoin
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.CompactOpen
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# Simplex Quotient Presentations of Iterated Topological Joins

For a discrete topological space `A`, the `(n + 1)`-fold iterated topological join
`TopJoin.iteratedJoin n A` admits a canonical surjective quotient presentation from the locally
compact Hausdorff product `Convexity.StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A)`. This module
constructs that simplex quotient presentation, its barycentric coordinate weight functions and
disjoint open stars, Hausdorffness of `TopJoin.iteratedJoin n A`, compact-range factorization into
finite subsets of `A`, and join concatenation homeomorphisms `E_m A * E_n A ≃ₜ_G E_{m+n+1} A` for
finite `A` together with compact-parameterized join continuity for arbitrary discrete `A`. All
results are proved under standard Lean axioms.

## Main declarations

* `TopJoin.simplexConeMap`, `TopJoin.simplexQuot`, `TopJoin.iteratedWeight`, `TopJoin.openStar`,
  `TopJoin.joinSeg`: simplex cone quotient, iterated-join simplex quotient map, barycentric
  coordinate weights, open stars, and segment join concatenation.
* `TopJoin.isQuotientMap_simplexQuot`, `TopJoin.simplexQuot_eq_iff`, `TopJoin.isOpen_openStar`,
  `TopJoin.disjoint_openStar`, `TopJoin.iUnion_openStar`,
  `TopJoin.exists_finset_of_continuous_iteratedJoin`,
  `TopJoin.continuous_joinIterated_seg_of_compact`, `TopJoin.joinIteratedEquivariantHomeomorph`:
  quotient property, fiber characterization, open-star covering, compact-range finiteness, and
  join concatenation.
-/

public section

universe u v

namespace TopJoin

open Convexity

/-! ### Standard simplex cone map -/

private lemma sum_weights_eq_one {n : ℕ} (w : StdSimplex ℝ (Fin n)) :
    ∑ i : Fin n, w.weights i = 1 := by
  have h := w.total
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h

private noncomputable def mkStdSimplex {n : ℕ} (f : Fin n → ℝ) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∑ i, f i = 1) : StdSimplex ℝ (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := by simpa using hf0 i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hf1

@[simp]
private lemma weights_mkStdSimplex {n : ℕ} (f : Fin n → ℝ) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∑ i, f i = 1) (i : Fin n) :
    (mkStdSimplex f hf0 hf1).weights i = f i := by
  simp [mkStdSimplex]

/-- Affine cone map `π_n : [0, 1] × Δ^n → Δ^{n+1}` sending `(s, u)` to `((1 - s) u, s)`. -/
noncomputable def simplexConeMap (n : ℕ) (p : unitInterval × StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex ℝ (Fin (n + 2)) :=
  mkStdSimplex
    (Fin.snoc (fun i : Fin (n + 1) ↦ (1 - (p.1 : ℝ)) * p.2.weights i) (p.1 : ℝ))
    (fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using p.1.2.1
      · simp only [Fin.snoc_castSucc]
        exact mul_nonneg (sub_nonneg.mpr p.1.2.2) (p.2.weights_nonneg i))
    (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, sum_weights_eq_one, mul_one,
        sub_add_cancel])

@[simp, grind =]
theorem simplexConeMap_weights_castSucc (n : ℕ) (s : unitInterval)
    (u : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (simplexConeMap n (s, u)).weights i.castSucc = (1 - (s : ℝ)) * u.weights i := by
  simp [simplexConeMap]

@[simp, grind =]
theorem simplexConeMap_weights_last (n : ℕ) (s : unitInterval)
    (u : StdSimplex ℝ (Fin (n + 1))) :
    (simplexConeMap n (s, u)).weights (Fin.last (n + 1)) = (s : ℝ) := by
  simp [simplexConeMap]

/-- Continuity of `TopJoin.simplexConeMap`. -/
theorem continuous_simplexConeMap (n : ℕ) : Continuous (simplexConeMap n) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff,
    continuous_pi_iff]
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hEq : (fun p : unitInterval × StdSimplex ℝ (Fin (n + 1)) ↦
        (simplexConeMap n p).weights (Fin.last (n + 1))) = fun p ↦ (p.1 : ℝ) := by
      ext ⟨s, u⟩; exact simplexConeMap_weights_last n s u
    change Continuous (fun p ↦ (simplexConeMap n p).weights (Fin.last (n + 1)))
    rw [hEq]
    exact continuous_subtype_val.comp continuous_fst
  · have hEq : (fun p : unitInterval × StdSimplex ℝ (Fin (n + 1)) ↦
        (simplexConeMap n p).weights i.castSucc) =
        fun p ↦ (1 - (p.1 : ℝ)) * p.2.weights i := by
      ext ⟨s, u⟩; exact simplexConeMap_weights_castSucc n s u i
    change Continuous (fun p ↦ (simplexConeMap n p).weights i.castSucc)
    rw [hEq]
    have hc1 : Continuous (fun p : unitInterval × StdSimplex ℝ (Fin (n + 1)) ↦
        1 - (p.1 : ℝ)) := continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    exact hc1.mul ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)

private noncomputable def simplexSlice {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2))) :
    StdSimplex ℝ (Fin (n + 1)) := by
  classical
  exact if hw : w.weights (Fin.last (n + 1)) = 1 then StdSimplex.single 0
    else mkStdSimplex (fun i ↦ w.weights i.castSucc / (1 - w.weights (Fin.last (n + 1))))
      (fun i ↦ div_nonneg (w.weights_nonneg _) (sub_nonneg.mpr (w.weights_apply_le_one _)))
      (by
        have hsum := sum_weights_eq_one w
        rw [Fin.sum_univ_castSucc] at hsum
        have hne : 1 - w.weights (Fin.last (n + 1)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [show ∑ i : Fin (n + 1), w.weights i.castSucc =
          1 - w.weights (Fin.last (n + 1)) by linarith, mul_inv_cancel₀ hne])

private def simplexLastUnit {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2))) : unitInterval :=
  ⟨w.weights (Fin.last (n + 1)), w.weights_nonneg _, w.weights_apply_le_one _⟩

private lemma simplexConeMap_slice {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2))) :
    simplexConeMap n (simplexLastUnit w, simplexSlice w) = w := by
  classical
  apply StdSimplex.ext; ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [simplexLastUnit]
  · simp only [simplexConeMap_weights_castSucc, simplexLastUnit]
    by_cases hw : w.weights (Fin.last (n + 1)) = 1
    · have hsum := sum_weights_eq_one w
      rw [Fin.sum_univ_castSucc, hw] at hsum
      have h0 : ∑ k : Fin (n + 1), w.weights k.castSucc = 0 := by linarith
      have hi0 : w.weights i.castSucc = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ w.weights_nonneg _) |>.mp h0 i
          (Finset.mem_univ i)
      simp [hw, hi0]
    · have hne : 1 - w.weights (Fin.last (n + 1)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      simp [simplexSlice, hw, mul_div_cancel₀ _ hne]

private lemma simplexSlice_simplexConeMap {n : ℕ} (s : unitInterval)
    (u : StdSimplex ℝ (Fin (n + 1))) (hs : (s : ℝ) ≠ 1) :
    simplexSlice (simplexConeMap n (s, u)) = u := by
  classical
  apply StdSimplex.ext; ext i
  have hne : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp [simplexSlice, hs, mul_div_cancel_left₀ _ hne]

/-- Surjectivity of `TopJoin.simplexConeMap`. -/
theorem surjective_simplexConeMap (n : ℕ) : Function.Surjective (simplexConeMap n) :=
  fun w ↦ ⟨(simplexLastUnit w, simplexSlice w), simplexConeMap_slice w⟩

/-- `TopJoin.simplexConeMap` is a topological quotient map. -/
theorem isQuotientMap_simplexConeMap (n : ℕ) : Topology.IsQuotientMap (simplexConeMap n) :=
  (continuous_simplexConeMap n).isClosedMap.isQuotientMap (continuous_simplexConeMap n)
    (surjective_simplexConeMap n)

/-! ### Simplex quotient presentation of `TopJoin.iteratedJoin` -/

/-- Canonical simplex quotient map `q_n : Δ^n × A^{n+1} → E_n A` onto `TopJoin.iteratedJoin n A`. -/
noncomputable def simplexQuot :
    (n : ℕ) → (A : Type u) → [TopologicalSpace A] → [DiscreteTopology A] →
      StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A) → iteratedJoin n A
  | 0, _, _, _, p => p.2 0
  | n + 1, A, _, _, p =>
      seg (simplexLastUnit p.1)
        (simplexQuot n A (simplexSlice p.1, p.2 ∘ Fin.castSucc))
        (p.2 (Fin.last (n + 1)))

@[simp, grind =]
theorem simplexQuot_zero {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (w : StdSimplex ℝ (Fin 1)) (a : Fin 1 → A) :
    simplexQuot 0 A (w, a) = a 0 := by
  simp only [simplexQuot]
  rfl

@[simp, grind =]
theorem simplexQuot_simplexConeMap (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (s : unitInterval) (u : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 2) → A) :
    simplexQuot (n + 1) A (simplexConeMap n (s, u), a) =
      seg s (simplexQuot n A (u, a ∘ Fin.castSucc)) (a (Fin.last (n + 1))) := by
  simp only [simplexQuot]
  have hs_unit : simplexLastUnit (simplexConeMap n (s, u)) = s := by
    ext; simp [simplexLastUnit]
  rw [hs_unit]
  by_cases hs : s = 1
  · subst hs
    exact (seg_one _ _).trans (seg_one _ _).symm
  · have hs' : (s : ℝ) ≠ 1 := fun h ↦ hs (Subtype.ext h)
    rw [simplexSlice_simplexConeMap s u hs']

/-- Continuity of `TopJoin.simplexQuot n A` on `Δ^n × A^{n+1}` for discrete `A`. -/
theorem continuous_simplexQuot (n : ℕ) (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (simplexQuot n A) := by
  induction n with
  | zero =>
      have hBase : Continuous (fun p : StdSimplex ℝ (Fin 1) × (Fin 1 → A) ↦ p.2 0) :=
        (continuous_apply 0).comp continuous_snd
      exact hBase.congr fun ⟨w, a⟩ ↦ (simplexQuot_zero w a).symm
  | succ n ih =>
      rw [continuous_prod_of_discrete_right]
      intro a
      refine (isQuotientMap_simplexConeMap n).continuous_iff.mpr ?_
      have hBase : Continuous (fun su : unitInterval × StdSimplex ℝ (Fin (n + 1)) ↦
          seg su.1 (simplexQuot n A (su.2, a ∘ Fin.castSucc)) (a (Fin.last (n + 1)))) :=
        continuous_seg.comp (continuous_fst.prodMk
          ((ih.comp (continuous_snd.prodMk continuous_const)).prodMk continuous_const))
      exact hBase.congr fun ⟨s, u⟩ ↦ (simplexQuot_simplexConeMap n s u a).symm

private lemma isEmpty_iteratedJoin_of_isEmpty (n : ℕ) (A : Type u) [hA : IsEmpty A] :
    IsEmpty (iteratedJoin n A) := by
  induction n with
  | zero => exact hA
  | succ m ihm =>
      refine ⟨fun w ↦ ?_⟩
      induction w using TopJoin.ind with
      | hinl l => exact ihm.false l
      | hinr r => exact hA.false r
      | hseg _ l _ => exact ihm.false l

/-- Surjectivity of `TopJoin.simplexQuot n A`. -/
theorem surjective_simplexQuot (n : ℕ) (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    Function.Surjective (simplexQuot n A) := by
  induction n with
  | zero =>
      intro z
      exact ⟨(StdSimplex.single 0, fun _ ↦ z), simplexQuot_zero _ _⟩
  | succ n ih =>
      intro z
      induction z using TopJoin.ind with
      | hinl x =>
          by_cases hA : Nonempty A
          · obtain ⟨a₀⟩ := hA
            obtain ⟨⟨u, a⟩, rfl⟩ := ih x
            refine ⟨(simplexConeMap n (0, u), Fin.snoc a a₀), ?_⟩
            have hcast : Fin.snoc a a₀ ∘ Fin.castSucc = a := by ext i; simp
            rw [simplexQuot_simplexConeMap, hcast]
            exact seg_zero _ _
          · rw [not_nonempty_iff] at hA
            exact (isEmpty_iteratedJoin_of_isEmpty n A).elim x
      | hinr y =>
          refine ⟨(simplexConeMap n (1, StdSimplex.single 0), fun _ ↦ y), ?_⟩
          rw [simplexQuot_simplexConeMap]
          exact seg_one _ _
      | hseg s x y =>
          obtain ⟨⟨u, a⟩, rfl⟩ := ih x
          refine ⟨(simplexConeMap n (s, u), Fin.snoc a y), ?_⟩
          have hcast : Fin.snoc a y ∘ Fin.castSucc = a := by ext i; simp
          rw [simplexQuot_simplexConeMap, hcast, Fin.snoc_last]

private structure CoindWrap (Y : Type u) where
  val : Y

/-- `TopJoin.simplexQuot n A` is a topological quotient map for every discrete space `A`. -/
theorem isQuotientMap_simplexQuot (n : ℕ) (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    Topology.IsQuotientMap (simplexQuot n A) := by
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    induction n with
    | zero =>
        have : DiscreteTopology (iteratedJoin 0 A) := ‹DiscreteTopology A›
        exact ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦
          ⟨fun hs ↦ hs.preimage (continuous_simplexQuot 0 A), fun _ ↦ isOpen_discrete s⟩⟩,
          surjective_simplexQuot 0 A⟩
    | succ n ih =>
        refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦
          ⟨fun hs ↦ hs.preimage (continuous_simplexQuot (n + 1) A), fun hs ↦ ?_⟩⟩,
          surjective_simplexQuot (n + 1) A⟩
        let instZ : TopologicalSpace (CoindWrap (iteratedJoin (n + 1) A)) :=
          TopologicalSpace.coinduced (CoindWrap.mk ∘ simplexQuot (n + 1) A) inferInstance
        let g : iteratedJoin (n + 1) A → CoindWrap (iteratedJoin (n + 1) A) := CoindWrap.mk
        have hg_comp : @Continuous _ _ _ instZ (g ∘ simplexQuot (n + 1) A) :=
          continuous_coinduced_rng
        have hg : @Continuous _ _ _ instZ g := by
          let _ : TopologicalSpace (CoindWrap (iteratedJoin (n + 1) A)) := instZ
          refine isQuotientMap_quot_mk.continuous_iff.mpr ?_
          have hSum : Continuous
              (Sum.elim (fun x : iteratedJoin n A ↦ g (inl x))
                (Sum.elim (fun y : A ↦ g (inr y))
                  (fun p : unitInterval × iteratedJoin n A × A ↦ g (seg p.1 p.2.1 p.2.2)))) := by
            refine Continuous.sumElim ?_ (Continuous.sumElim continuous_of_discreteTopology ?_)
            · refine ih.continuous_iff.mpr ?_
              have hSnoc : Continuous (fun a : Fin (n + 1) → A ↦
                  (Fin.snoc a a₀ : Fin (n + 2) → A)) := continuous_of_discreteTopology
              have hBase : Continuous (fun ua : StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A) ↦
                  (g ∘ simplexQuot (n + 1) A)
                    (simplexConeMap n (0, ua.1), Fin.snoc ua.2 a₀)) :=
                hg_comp.comp (Continuous.prodMk
                  ((continuous_simplexConeMap n).comp (continuous_const.prodMk continuous_fst))
                  (hSnoc.comp continuous_snd))
              refine hBase.congr fun ⟨u, a⟩ ↦ ?_
              have hcast : Fin.snoc a a₀ ∘ Fin.castSucc = a := by ext i; simp
              change g (simplexQuot (n + 1) A (simplexConeMap n (0, u), Fin.snoc a a₀)) =
                g (inl (simplexQuot n A (u, a)))
              rw [simplexQuot_simplexConeMap, hcast, seg_zero]
            · suffices hAssoc : Continuous
                  (fun q : (unitInterval × iteratedJoin n A) × A ↦ g (seg q.1.1 q.1.2 q.2)) by
                exact (hAssoc.comp ((continuous_fst.prodMk
                  (continuous_fst.comp continuous_snd)).prodMk
                  (continuous_snd.comp continuous_snd))).congr fun ⟨_, _, _⟩ ↦ rfl
              rw [continuous_prod_of_discrete_right]
              intro b
              refine ih.continuous_lift_prod_right ?_
              have hSnoc : Continuous (fun a : Fin (n + 1) → A ↦
                  (Fin.snoc a b : Fin (n + 2) → A)) := continuous_of_discreteTopology
              have hBase : Continuous
                  (fun p : unitInterval × (StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A)) ↦
                    (g ∘ simplexQuot (n + 1) A)
                      (simplexConeMap n (p.1, p.2.1), Fin.snoc p.2.2 b)) :=
                hg_comp.comp (Continuous.prodMk
                  ((continuous_simplexConeMap n).comp
                    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
                  (hSnoc.comp (continuous_snd.comp continuous_snd)))
              refine hBase.congr fun ⟨t, u, a⟩ ↦ ?_
              have hcast : Fin.snoc a b ∘ Fin.castSucc = a := by ext i; simp
              change g (simplexQuot (n + 1) A (simplexConeMap n (t, u), Fin.snoc a b)) =
                g (seg t (simplexQuot n A (u, a)) b)
              rw [simplexQuot_simplexConeMap, hcast, Fin.snoc_last]
          exact hSum.congr (by rintro (x | y | ⟨t, x, y⟩) <;> rfl)
        have hsZ : @IsOpen (CoindWrap (iteratedJoin (n + 1) A)) instZ (CoindWrap.val ⁻¹' s) := hs
        exact hsZ.preimage hg
  · rw [not_nonempty_iff] at hA
    have hCod : IsEmpty (iteratedJoin n A) := isEmpty_iteratedJoin_of_isEmpty n A
    refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦
      ⟨fun hs ↦ hs.preimage (continuous_simplexQuot n A), fun _ ↦ ?_⟩⟩, fun y ↦ hCod.elim y⟩
    have hs_empty : s = ∅ := Set.eq_empty_of_forall_notMem fun y _ ↦ hCod.false y
    rw [hs_empty]
    exact isOpen_empty

/-- Diagonal `G`-equivariance of `TopJoin.simplexQuot n A`. -/
theorem simplexQuot_smul {G : Type*} (n : ℕ) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [SMul G A] (g : G) (w : StdSimplex ℝ (Fin (n + 1)))
    (a : Fin (n + 1) → A) :
    simplexQuot n A (w, fun i ↦ g • a i) = g • simplexQuot n A (w, a) := by
  induction n with
  | zero =>
      rw [simplexQuot_zero, simplexQuot_zero]
      rfl
  | succ n ih =>
      rw [← simplexConeMap_slice w, simplexQuot_simplexConeMap, simplexQuot_simplexConeMap]
      have hcast : ((fun i ↦ g • a i) ∘ Fin.castSucc) = fun i ↦ g • a i.castSucc := rfl
      rw [hcast, ih]
      rfl

private lemma stdSimplex_fin_one_eq (w w' : StdSimplex ℝ (Fin 1)) : w = w' := by
  apply StdSimplex.ext
  apply Finsupp.ext
  intro i
  fin_cases i
  have h1 := sum_weights_eq_one w
  have h2 := sum_weights_eq_one w'
  rw [Fin.sum_univ_one] at h1 h2
  exact h1.trans h2.symm

/-- Fiber characterization of `TopJoin.simplexQuot n A`: two simplex-tuple pairs map to the same
point of `E_n A` if and only if their barycentric weights coincide and their vertex coordinates
agree at every positive-weight index. -/
theorem simplexQuot_eq_iff (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (w w' : StdSimplex ℝ (Fin (n + 1))) (a a' : Fin (n + 1) → A) :
    simplexQuot n A (w, a) = simplexQuot n A (w', a') ↔
      w = w' ∧ ∀ j : Fin (n + 1), 0 < w.weights j → a j = a' j := by
  induction n with
  | zero =>
      rw [simplexQuot_zero, simplexQuot_zero]
      refine ⟨fun h ↦ ⟨stdSimplex_fin_one_eq w w', fun j _ ↦ ?_⟩, fun ⟨_, h⟩ ↦ h 0 ?_⟩
      · fin_cases j; exact h
      · have h1 := sum_weights_eq_one w
        rw [Fin.sum_univ_one] at h1
        linarith
  | succ n ih =>
      obtain ⟨⟨s, u⟩, rfl⟩ := surjective_simplexConeMap n w
      obtain ⟨⟨s', u'⟩, rfl⟩ := surjective_simplexConeMap n w'
      rw [simplexQuot_simplexConeMap, simplexQuot_simplexConeMap]
      constructor
      · intro hseg
        have hrel : TopJoin.rel
            (.inr (.inr (s, simplexQuot n A (u, a ∘ Fin.castSucc), a (Fin.last (n + 1)))))
            (.inr (.inr (s', simplexQuot n A (u', a' ∘ Fin.castSucc), a' (Fin.last (n + 1))))) :=
          Quotient.exact hseg
        rcases hrel with ⟨hs0, hs'0, hx⟩ | ⟨hs1, hs'1, hy⟩ | ⟨hss, hx, hy⟩
        · subst hs0; subst hs'0
          obtain ⟨rfl, ha⟩ := (ih u u' _ _).mp hx
          refine ⟨rfl, fun j hj ↦ Fin.lastCases ?_ (fun i hi ↦ ?_) j hj⟩
          · intro hj'; rw [simplexConeMap_weights_last] at hj'; exact False.elim (lt_irrefl 0 hj')
          · simp only [simplexConeMap_weights_castSucc, Set.Icc.coe_zero, sub_zero, one_mul] at hi
            exact ha i hi
        · subst hs1; subst hs'1
          have hcone : simplexConeMap n (1, u) = simplexConeMap n (1, u') := by
            apply StdSimplex.ext; apply Finsupp.ext; intro j
            refine Fin.lastCases (by simp) (fun i ↦ by simp) j
          refine ⟨hcone, fun j hj ↦ Fin.lastCases (fun _ ↦ hy) (fun i hi ↦ ?_) j hj⟩
          simp at hi
        · subst hss
          obtain ⟨rfl, ha⟩ := (ih u u' _ _).mp hx
          refine ⟨rfl, fun j hj ↦ Fin.lastCases (fun _ ↦ hy) (fun i hi ↦ ?_) j hj⟩
          simp only [simplexConeMap_weights_castSucc] at hi
          have h1s : 0 < 1 - (s : ℝ) := by
            by_contra hle
            have h1s0 : 1 - (s : ℝ) = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr s.2.2)
            rw [h1s0, zero_mul] at hi
            exact lt_irrefl 0 hi
          exact ha i (pos_of_mul_pos_right hi h1s.le)
      · rintro ⟨hcone, ha⟩
        have hss : s = s' := by
          ext
          have hlast := congrArg (fun x ↦ x.weights (Fin.last (n + 1))) hcone
          simpa using hlast
        subst hss
        by_cases hs1 : s = 1
        · subst hs1
          have hlast : a (Fin.last (n + 1)) = a' (Fin.last (n + 1)) :=
            ha (Fin.last (n + 1)) (by simp)
          rw [seg_one, seg_one, hlast]
        · have hs1' : (s : ℝ) ≠ 1 := fun h ↦ hs1 (Subtype.ext h)
          have huu : u = u' := by
            have h1 := simplexSlice_simplexConeMap s u hs1'
            have h2 := simplexSlice_simplexConeMap s u' hs1'
            rw [← h1, hcone, h2]
          subst huu
          have h1s : 0 < 1 - (s : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr s.2.2)
            (sub_ne_zero.mpr (Ne.symm hs1')).symm
          have hx : simplexQuot n A (u, a ∘ Fin.castSucc) =
              simplexQuot n A (u, a' ∘ Fin.castSucc) :=
            (ih u u _ _).mpr ⟨rfl, fun i hi ↦ ha i.castSucc (by
              simp only [simplexConeMap_weights_castSucc]; exact mul_pos h1s hi)⟩
          by_cases hs0 : s = 0
          · subst hs0
            rw [seg_zero, seg_zero, hx]
          · have hs0' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1
              (fun h ↦ hs0 (Subtype.ext h.symm))
            have hy : a (Fin.last (n + 1)) = a' (Fin.last (n + 1)) :=
              ha (Fin.last (n + 1)) (by simpa using hs0')
            rw [hx, hy]

/-! ### Barycentric weight functions, open stars, Hausdorffness, and compact factorization -/

private noncomputable def weightLast (n : ℕ) (A : Type u) [TopologicalSpace A] :
    C(iteratedJoin (n + 1) A, ℝ) :=
  TopJoin.desc (ContinuousMap.const (iteratedJoin n A) 0) (ContinuousMap.const A 1)
    ⟨fun p ↦ (p.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable def weightCastSucc (n : ℕ) {A : Type u} [TopologicalSpace A]
    (w : C(iteratedJoin n A, ℝ)) : C(iteratedJoin (n + 1) A, ℝ) :=
  TopJoin.desc w (ContinuousMap.const A 0)
    ⟨fun p ↦ (1 - (p.1 : ℝ)) * w p.2.1,
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (w.continuous.comp (continuous_fst.comp continuous_snd))⟩
    (fun x _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Continuous `j`-th barycentric weight `w_j : C(E_n A, ℝ)` on `TopJoin.iteratedJoin n A`. -/
noncomputable def iteratedWeight :
    (n : ℕ) → {A : Type u} → [TopologicalSpace A] → [DiscreteTopology A] →
      Fin (n + 1) → C(iteratedJoin n A, ℝ)
  | 0, A, _, _, _ => ContinuousMap.const A 1
  | n + 1, A, _, _, j =>
      Fin.lastCases (weightLast n A) (fun i ↦ weightCastSucc n (iteratedWeight n i)) j

@[simp, grind =]
theorem iteratedWeight_simplexQuot (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (j : Fin (n + 1)) (w : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1) → A) :
    iteratedWeight n j (simplexQuot n A (w, a)) = w.weights j := by
  induction n with
  | zero =>
      fin_cases j
      have h1 := sum_weights_eq_one w
      rw [Fin.sum_univ_one] at h1
      simp only [iteratedWeight]
      exact h1.symm
  | succ n ih =>
      obtain ⟨⟨s, u⟩, rfl⟩ := surjective_simplexConeMap n w
      rw [simplexQuot_simplexConeMap]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [simplexConeMap_weights_last]
        simp only [iteratedWeight, Fin.lastCases_last]
        rfl
      · rw [simplexConeMap_weights_castSucc]
        simp only [iteratedWeight, Fin.lastCases_castSucc]
        exact congrArg ((1 - (s : ℝ)) * ·) (ih i u (a ∘ Fin.castSucc))

/-- Every barycentric weight `TopJoin.iteratedWeight n j z` is nonnegative. -/
theorem iteratedWeight_nonneg (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (j : Fin (n + 1)) (z : iteratedJoin n A) :
    0 ≤ iteratedWeight n j z := by
  obtain ⟨⟨w, a⟩, rfl⟩ := surjective_simplexQuot n A z
  rw [iteratedWeight_simplexQuot]
  exact w.weights_nonneg j

/-- The barycentric weights `TopJoin.iteratedWeight n j z` sum to `1` over `j : Fin (n + 1)`. -/
theorem sum_iteratedWeight_eq_one (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (z : iteratedJoin n A) :
    ∑ j : Fin (n + 1), iteratedWeight n j z = 1 := by
  obtain ⟨⟨w, a⟩, rfl⟩ := surjective_simplexQuot n A z
  simp_rw [iteratedWeight_simplexQuot]
  exact sum_weights_eq_one w

/-- `G`-invariance of `TopJoin.iteratedWeight n j`. -/
@[simp, grind =]
theorem iteratedWeight_smul {G : Type*} (n : ℕ) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [SMul G A] (j : Fin (n + 1)) (g : G) (z : iteratedJoin n A) :
    iteratedWeight n j (g • z) = iteratedWeight n j z := by
  obtain ⟨⟨w, a⟩, rfl⟩ := surjective_simplexQuot n A z
  rw [← simplexQuot_smul, iteratedWeight_simplexQuot, iteratedWeight_simplexQuot]

/-- Open star `U_{a₀, j} ⊆ E_n A` where `w_j > 0` and the `j`-th join coordinate equals `a₀`. -/
def openStar (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (a₀ : A) (j : Fin (n + 1)) : Set (iteratedJoin n A) :=
  { z | ∃ (w : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1) → A),
    simplexQuot n A (w, a) = z ∧ 0 < w.weights j ∧ a j = a₀ }

@[simp, grind =]
theorem mem_openStar_simplexQuot_iff (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (a₀ : A) (j : Fin (n + 1)) (w : StdSimplex ℝ (Fin (n + 1))) (a : Fin (n + 1) → A) :
    simplexQuot n A (w, a) ∈ openStar n a₀ j ↔ 0 < w.weights j ∧ a j = a₀ := by
  refine ⟨?_, fun ⟨hw, ha⟩ ↦ ⟨w, a, rfl, hw, ha⟩⟩
  rintro ⟨w', a', heq, hw', rfl⟩
  obtain ⟨rfl, ha⟩ := (simplexQuot_eq_iff n w' w a' a).mp heq
  exact ⟨hw', (ha j hw').symm⟩

theorem pos_iteratedWeight_of_mem_openStar {n : ℕ} {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] {a₀ : A} {j : Fin (n + 1)} {z : iteratedJoin n A}
    (hz : z ∈ openStar n a₀ j) : 0 < iteratedWeight n j z := by
  obtain ⟨w, a, rfl, hw, -⟩ := hz
  rwa [iteratedWeight_simplexQuot]

theorem exists_mem_openStar_of_pos_iteratedWeight {n : ℕ} {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] {j : Fin (n + 1)} {z : iteratedJoin n A}
    (hz : 0 < iteratedWeight n j z) : ∃ a₀ : A, z ∈ openStar n a₀ j := by
  obtain ⟨⟨w, a⟩, rfl⟩ := surjective_simplexQuot n A z
  rw [iteratedWeight_simplexQuot] at hz
  exact ⟨a j, (mem_openStar_simplexQuot_iff n (a j) j w a).mpr ⟨hz, rfl⟩⟩

/-- Each star `TopJoin.openStar n a₀ j` is open in `TopJoin.iteratedJoin n A`. -/
theorem isOpen_openStar (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (a₀ : A) (j : Fin (n + 1)) : IsOpen (openStar n a₀ j) := by
  rw [← (isQuotientMap_simplexQuot n A).isOpen_preimage]
  have hpre : simplexQuot n A ⁻¹' openStar n a₀ j =
      { w : StdSimplex ℝ (Fin (n + 1)) | 0 < w.weights j } ×ˢ
        { a : Fin (n + 1) → A | a j = a₀ } := by
    ext ⟨w, a⟩
    simp [mem_openStar_simplexQuot_iff]
  rw [hpre]
  exact (isOpen_lt continuous_const (StdSimplex.continuous_weights_apply ℝ j)).prod
    (isOpen_discrete _)

theorem eq_of_mem_openStar {n : ℕ} {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    {a₀ a₁ : A} {j : Fin (n + 1)} {z : iteratedJoin n A}
    (h0 : z ∈ openStar n a₀ j) (h1 : z ∈ openStar n a₁ j) : a₀ = a₁ := by
  obtain ⟨⟨w, a⟩, rfl⟩ := surjective_simplexQuot n A z
  rw [mem_openStar_simplexQuot_iff] at h0 h1
  exact h0.2.symm.trans h1.2

/-- For fixed `j`, distinct elements `a₀ ≠ a₁` determine disjoint open stars in `E_n A`. -/
theorem disjoint_openStar (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    {a₀ a₁ : A} (hne : a₀ ≠ a₁) (j : Fin (n + 1)) :
    Disjoint (openStar n a₀ j) (openStar n a₁ j) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ hne (eq_of_mem_openStar h0 h1)

/-- The open stars `TopJoin.openStar n a₀ j` cover `TopJoin.iteratedJoin n A`. -/
theorem iUnion_openStar (n : ℕ) (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    (⋃ (j : Fin (n + 1)) (a₀ : A), openStar n a₀ j) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨⟨w, a⟩, rfl⟩ := surjective_simplexQuot n A z
  have hsum := sum_weights_eq_one w
  have hex : ∃ j : Fin (n + 1), 0 < w.weights j := by
    by_contra! hle
    have h0 : ∑ j : Fin (n + 1), w.weights j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hle j) (w.weights_nonneg j)
    linarith
  obtain ⟨j, hj⟩ := hex
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨a j,
    (mem_openStar_simplexQuot_iff n (a j) j w a).mpr ⟨hj, rfl⟩⟩⟩

theorem smul_mem_openStar {G : Type*} {n : ℕ} {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [SMul G A] {a₀ : A} {j : Fin (n + 1)} {z : iteratedJoin n A}
    (g : G) (hz : z ∈ openStar n a₀ j) : g • z ∈ openStar n (g • a₀) j := by
  obtain ⟨w, a, rfl, hw, rfl⟩ := hz
  exact ⟨w, fun i ↦ g • a i, simplexQuot_smul n g w a, hw, rfl⟩

/-- `TopJoin.iteratedJoin n A` is Hausdorff for every discrete space `A`. -/
instance instT2SpaceIteratedJoin (n : ℕ) (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    T2Space (iteratedJoin n A) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  obtain ⟨⟨w₁, a₁⟩, rfl⟩ := surjective_simplexQuot n A z₁
  obtain ⟨⟨w₂, a₂⟩, rfl⟩ := surjective_simplexQuot n A z₂
  by_cases hw : w₁ = w₂
  · subst hw
    have hex : ∃ j : Fin (n + 1), 0 < w₁.weights j ∧ a₁ j ≠ a₂ j := by
      by_contra! hall
      exact hne ((simplexQuot_eq_iff n w₁ w₁ a₁ a₂).mpr ⟨rfl, hall⟩)
    obtain ⟨j, hj, haj⟩ := hex
    exact ⟨openStar n (a₁ j) j, openStar n (a₂ j) j,
      isOpen_openStar n (a₁ j) j, isOpen_openStar n (a₂ j) j,
      (mem_openStar_simplexQuot_iff n (a₁ j) j w₁ a₁).mpr ⟨hj, rfl⟩,
      (mem_openStar_simplexQuot_iff n (a₂ j) j w₁ a₂).mpr ⟨hj, rfl⟩,
      disjoint_openStar n haj j⟩
  · have hex : ∃ j : Fin (n + 1), w₁.weights j ≠ w₂.weights j := by
      by_contra! hall
      exact hw (StdSimplex.ext (Finsupp.ext hall))
    obtain ⟨j, hj⟩ := hex
    obtain ⟨U, V, hU, hV, hw₁U, hw₂V, hUV⟩ := t2_separation hj
    exact ⟨iteratedWeight n j ⁻¹' U, iteratedWeight n j ⁻¹' V,
      hU.preimage (iteratedWeight n j).continuous,
      hV.preimage (iteratedWeight n j).continuous,
      by simpa using hw₁U, by simpa using hw₂V, hUV.preimage _⟩

/-- When `A` is finite discrete, `TopJoin.iteratedJoin n A` is compact. -/
instance instCompactSpaceIteratedJoin (n : ℕ) (A : Type u) [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] : CompactSpace (iteratedJoin n A) :=
  ⟨by
    rw [← Set.range_eq_univ.mpr (surjective_simplexQuot n A)]
    exact isCompact_range (continuous_simplexQuot n A)⟩

/-- Any continuous map from a compact space `K` into `TopJoin.iteratedJoin n A` meets only finitely
many open stars `U_{a₀, j}` and therefore has positive-weight coordinates supported in a finite
subset `F : Finset A`. -/
theorem exists_finset_of_continuous_iteratedJoin {K : Type v} [TopologicalSpace K] [CompactSpace K]
    (n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (φ : C(K, iteratedJoin n A)) :
    ∃ F : Finset A, ∀ (x : K) (j : Fin (n + 1)),
      0 < iteratedWeight n j (φ x) → ∃ a₀ ∈ F, φ x ∈ openStar n a₀ j := by
  classical
  have hfin : ∀ j : Fin (n + 1), { a : A | ∃ x : K, φ x ∈ openStar n a j }.Finite := by
    intro j
    let B := { a : A | ∃ x : K, φ x ∈ openStar n a j }
    choose xOf hxOf using fun b : B ↦ b.2
    let zOf : B → iteratedJoin n A := fun b ↦ φ (xOf b)
    have hz_inj : Function.Injective zOf := by
      intro b₁ b₂ h
      have h1 : zOf b₁ ∈ openStar n b₁.1 j := hxOf b₁
      have h2 : zOf b₁ ∈ openStar n b₂.1 j := h ▸ hxOf b₂
      exact Subtype.ext (eq_of_mem_openStar h1 h2)
    have hClosed : ∀ T : Set (iteratedJoin n A), T ⊆ Set.range zOf → IsClosed T := by
      intro T hT
      rw [← (isQuotientMap_simplexQuot n A).isClosed_preimage, ← isOpen_compl_iff, isOpen_prod_iff]
      intro w a hwa
      have hSub :
          ({ w' : StdSimplex ℝ (Fin (n + 1)) | simplexQuot n A (w', a) ∈ T }).Subsingleton := by
        intro w₁ hw₁ w₂ hw₂
        obtain ⟨b₁, hb₁⟩ := hT hw₁
        obtain ⟨b₂, hb₂⟩ := hT hw₂
        have hm₁ : simplexQuot n A (w₁, a) ∈ openStar n b₁.1 j := hb₁ ▸ hxOf b₁
        have hm₂ : simplexQuot n A (w₂, a) ∈ openStar n b₂.1 j := hb₂ ▸ hxOf b₂
        rw [mem_openStar_simplexQuot_iff] at hm₁ hm₂
        have hb : b₁ = b₂ := Subtype.ext (hm₁.2.symm.trans hm₂.2)
        subst hb
        exact ((simplexQuot_eq_iff n w₁ w₂ a a).mp (hb₁.symm.trans hb₂)).1
      exact ⟨{ w' | simplexQuot n A (w', a) ∈ T }ᶜ, {a}, hSub.isClosed.isOpen_compl,
        isOpen_discrete _, hwa, rfl, fun ⟨_, a'⟩ ⟨hw', ha'⟩ ↦ by subst ha'; exact hw'⟩
    have hCompS : IsCompact (Set.range zOf) :=
      IsCompact.of_isClosed_subset (isCompact_range φ.continuous)
        (hClosed _ Set.Subset.rfl) (by rintro _ ⟨b, rfl⟩; exact ⟨xOf b, rfl⟩)
    obtain ⟨s, hs⟩ := hCompS.elim_finite_subcover
      (fun b : B ↦ (Set.range zOf \ {zOf b})ᶜ)
      (fun b ↦ (hClosed _ Set.sdiff_subset).isOpen_compl)
      (fun z hz ↦ by
        obtain ⟨b, rfl⟩ := hz
        exact Set.mem_iUnion.mpr ⟨b, fun h ↦ h.2 rfl⟩)
    have hB_fin : Finite B := by
      refine Finite.of_injective (f := fun b : B ↦ (⟨b, ?_⟩ : s))
        (fun b₁ b₂ h ↦ congrArg Subtype.val h)
      have hmem := hs ⟨b, rfl⟩
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨b', hb's, hb'⟩ := hmem
      have heq : zOf b = zOf b' := by
        by_contra hne
        exact hb' ⟨⟨b, rfl⟩, hne⟩
      rwa [hz_inj heq]
    exact Set.toFinite B
  refine ⟨Finset.univ.biUnion fun j ↦ (hfin j).toFinset, fun x j hj ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := exists_mem_openStar_of_pos_iteratedWeight hj
  exact ⟨a₀, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hfin j).mem_toFinset.mpr ⟨x, ha₀⟩⟩,
    ha₀⟩

/-! ### Join concatenation homeomorphism and compact-parameterized continuity -/

private def finJoinEquiv (m n : ℕ) : Fin (m + 1) ⊕ Fin (n + 1) ≃ Fin (m + n + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

private noncomputable def simplexJoinMap (m n : ℕ)
    (p : unitInterval × StdSimplex ℝ (Fin (m + 1)) × StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex ℝ (Fin (m + n + 2)) :=
  mkStdSimplex
    (fun j ↦ Sum.elim (fun i : Fin (m + 1) ↦ (1 - (p.1 : ℝ)) * p.2.1.weights i)
      (fun k : Fin (n + 1) ↦ (p.1 : ℝ) * p.2.2.weights k) ((finJoinEquiv m n).symm j))
    (fun j ↦ by
      rcases (finJoinEquiv m n).symm j with i | k
      · exact mul_nonneg (sub_nonneg.mpr p.1.2.2) (p.2.1.weights_nonneg i)
      · exact mul_nonneg p.1.2.1 (p.2.2.weights_nonneg k))
    (by
      rw [Equiv.sum_comp (finJoinEquiv m n).symm, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, sum_weights_eq_one, mul_one,
        sub_add_cancel])

private lemma simplexJoinMap_inl (m n : ℕ) (s : unitInterval)
    (u : StdSimplex ℝ (Fin (m + 1))) (v : StdSimplex ℝ (Fin (n + 1))) (i : Fin (m + 1)) :
    (simplexJoinMap m n (s, u, v)).weights (finJoinEquiv m n (.inl i)) =
      (1 - (s : ℝ)) * u.weights i := by
  simp [simplexJoinMap]

private lemma simplexJoinMap_inr (m n : ℕ) (s : unitInterval)
    (u : StdSimplex ℝ (Fin (m + 1))) (v : StdSimplex ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexJoinMap m n (s, u, v)).weights (finJoinEquiv m n (.inr k)) =
      (s : ℝ) * v.weights k := by
  simp [simplexJoinMap]

private lemma continuous_simplexJoinMap (m n : ℕ) : Continuous (simplexJoinMap m n) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + n + 2))).continuous_iff,
    continuous_pi_iff]
  intro j
  rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩
  · have hEq : (fun p : unitInterval × StdSimplex ℝ (Fin (m + 1)) × StdSimplex ℝ (Fin (n + 1)) ↦
        (simplexJoinMap m n p).weights (finJoinEquiv m n (.inl i))) =
        fun p ↦ (1 - (p.1 : ℝ)) * p.2.1.weights i := by
      ext ⟨s, u, v⟩; exact simplexJoinMap_inl m n s u v i
    change Continuous (fun p ↦ (simplexJoinMap m n p).weights (finJoinEquiv m n (.inl i)))
    rw [hEq]
    have hc1 : Continuous (fun p : unitInterval × StdSimplex ℝ (Fin (m + 1)) ×
        StdSimplex ℝ (Fin (n + 1)) ↦ 1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    exact hc1.mul
      ((StdSimplex.continuous_weights_apply ℝ i).comp (continuous_fst.comp continuous_snd))
  · have hEq : (fun p : unitInterval × StdSimplex ℝ (Fin (m + 1)) × StdSimplex ℝ (Fin (n + 1)) ↦
        (simplexJoinMap m n p).weights (finJoinEquiv m n (.inr k))) =
        fun p ↦ (p.1 : ℝ) * p.2.2.weights k := by
      ext ⟨s, u, v⟩; exact simplexJoinMap_inr m n s u v k
    change Continuous (fun p ↦ (simplexJoinMap m n p).weights (finJoinEquiv m n (.inr k)))
    rw [hEq]
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((StdSimplex.continuous_weights_apply ℝ k).comp (continuous_snd.comp continuous_snd))

private lemma surjective_simplexJoinMap (m n : ℕ) : Function.Surjective (simplexJoinMap m n) := by
  classical
  intro w
  let sReal : ℝ := ∑ k : Fin (n + 1), w.weights (finJoinEquiv m n (.inr k))
  have hs0 : 0 ≤ sReal := Finset.sum_nonneg fun k _ ↦ w.weights_nonneg _
  have htot : (∑ i : Fin (m + 1), w.weights (finJoinEquiv m n (.inl i))) + sReal = 1 := by
    have h1 := sum_weights_eq_one w
    rw [← Equiv.sum_comp (finJoinEquiv m n), Fintype.sum_sum_type] at h1
    exact h1
  have hs1 : sReal ≤ 1 := by
    have hl0 : 0 ≤ ∑ i : Fin (m + 1), w.weights (finJoinEquiv m n (.inl i)) :=
      Finset.sum_nonneg fun i _ ↦ w.weights_nonneg _
    linarith
  let s : unitInterval := ⟨sReal, hs0, hs1⟩
  let u : StdSimplex ℝ (Fin (m + 1)) :=
    if hs_eq1 : sReal = 1 then StdSimplex.single 0
    else mkStdSimplex (fun i ↦ w.weights (finJoinEquiv m n (.inl i)) / (1 - sReal))
      (fun i ↦ div_nonneg (w.weights_nonneg _) (sub_nonneg.mpr hs1))
      (by
        have hne : 1 - sReal ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_eq1)
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [show ∑ i : Fin (m + 1), w.weights (finJoinEquiv m n (.inl i)) =
          1 - sReal by linarith, mul_inv_cancel₀ hne])
  let v : StdSimplex ℝ (Fin (n + 1)) :=
    if hs_eq0 : sReal = 0 then StdSimplex.single 0
    else mkStdSimplex (fun k ↦ w.weights (finJoinEquiv m n (.inr k)) / sReal)
      (fun k ↦ div_nonneg (w.weights_nonneg _) hs0)
      (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hs_eq0)
  refine ⟨(s, u, v), ?_⟩
  apply StdSimplex.ext; apply Finsupp.ext; intro j
  rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩
  · rw [simplexJoinMap_inl]
    by_cases hs_eq1 : sReal = 1
    · have hl0 : ∑ i' : Fin (m + 1), w.weights (finJoinEquiv m n (.inl i')) = 0 := by linarith
      have hi0 : w.weights (finJoinEquiv m n (.inl i)) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ w.weights_nonneg _) |>.mp hl0 i
          (Finset.mem_univ i)
      simp [s, hs_eq1, hi0]
    · have hne : 1 - sReal ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_eq1)
      simp [s, u, hs_eq1, mul_div_cancel₀ _ hne]
  · rw [simplexJoinMap_inr]
    by_cases hs_eq0 : sReal = 0
    · have hk0 : w.weights (finJoinEquiv m n (.inr k)) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ w.weights_nonneg _) |>.mp hs_eq0 k
          (Finset.mem_univ k)
      simp [s, hs_eq0, hk0]
    · simp [s, v, hs_eq0, mul_div_cancel₀ _ hs_eq0]

private lemma isQuotientMap_simplexJoinMap (m n : ℕ) :
    Topology.IsQuotientMap (simplexJoinMap m n) :=
  (continuous_simplexJoinMap m n).isClosedMap.isQuotientMap (continuous_simplexJoinMap m n)
    (surjective_simplexJoinMap m n)

private def finJoinTuple {A : Type u} {m n : ℕ} (a : Fin (m + 1) → A) (b : Fin (n + 1) → A) :
    Fin (m + n + 2) → A :=
  fun j ↦ Sum.elim a b ((finJoinEquiv m n).symm j)

/-- Join segment concatenation `joinSeg m n s x y ∈ E_{m+n+1} A` sending `(s, q_m(u, a), q_n(v, b))`
to `q_{m+n+1}(((1-s) u, s v), (a, b))`. -/
noncomputable def joinSeg (m n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (s : unitInterval) (x : iteratedJoin m A) (y : iteratedJoin n A) :
    iteratedJoin (m + n + 1) A :=
  let ua := Classical.choose (surjective_simplexQuot m A x)
  let vb := Classical.choose (surjective_simplexQuot n A y)
  simplexQuot (m + n + 1) A (simplexJoinMap m n (s, ua.1, vb.1), finJoinTuple ua.2 vb.2)

private lemma joinSeg_simplexQuot (m n : ℕ) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] (s : unitInterval) (u : StdSimplex ℝ (Fin (m + 1)))
    (a : Fin (m + 1) → A) (v : StdSimplex ℝ (Fin (n + 1))) (b : Fin (n + 1) → A) :
    joinSeg m n s (simplexQuot m A (u, a)) (simplexQuot n A (v, b)) =
      simplexQuot (m + n + 1) A (simplexJoinMap m n (s, u, v), finJoinTuple a b) := by
  let ua := Classical.choose (surjective_simplexQuot m A (simplexQuot m A (u, a)))
  have hu : simplexQuot m A ua = simplexQuot m A (u, a) :=
    Classical.choose_spec (surjective_simplexQuot m A (simplexQuot m A (u, a)))
  let vb := Classical.choose (surjective_simplexQuot n A (simplexQuot n A (v, b)))
  have hv : simplexQuot n A vb = simplexQuot n A (v, b) :=
    Classical.choose_spec (surjective_simplexQuot n A (simplexQuot n A (v, b)))
  change simplexQuot (m + n + 1) A (simplexJoinMap m n (s, ua.1, vb.1), finJoinTuple ua.2 vb.2) = _
  obtain ⟨hw_u, ha⟩ := (simplexQuot_eq_iff m ua.1 u ua.2 a).mp hu
  obtain ⟨hw_v, hb⟩ := (simplexQuot_eq_iff n vb.1 v vb.2 b).mp hv
  rw [hw_u] at ha
  rw [hw_v] at hb
  rw [simplexQuot_eq_iff, hw_u, hw_v]
  refine ⟨rfl, fun j hj ↦ ?_⟩
  rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩
  · rw [simplexJoinMap_inl] at hj
    have h1s : 0 < 1 - (s : ℝ) := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (sub_nonneg.mpr s.2.2), zero_mul] at hj
      exact lt_irrefl 0 hj
    simp [finJoinTuple, ha i (pos_of_mul_pos_right hj h1s.le)]
  · rw [simplexJoinMap_inr] at hj
    have hs : 0 < (s : ℝ) := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) s.2.1, zero_mul] at hj
      exact lt_irrefl 0 hj
    simp [finJoinTuple, hb k (pos_of_mul_pos_right hj hs.le)]

theorem joinSeg_zero_eq (m n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (x : iteratedJoin m A) (y₁ y₂ : iteratedJoin n A) :
    joinSeg m n 0 x y₁ = joinSeg m n 0 x y₂ := by
  obtain ⟨⟨u, a⟩, rfl⟩ := surjective_simplexQuot m A x
  obtain ⟨⟨v₁, b₁⟩, rfl⟩ := surjective_simplexQuot n A y₁
  obtain ⟨⟨v₂, b₂⟩, rfl⟩ := surjective_simplexQuot n A y₂
  rw [joinSeg_simplexQuot, joinSeg_simplexQuot, simplexQuot_eq_iff]
  refine ⟨by
    apply StdSimplex.ext; apply Finsupp.ext; intro j
    rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩ <;>
      simp [simplexJoinMap_inl, simplexJoinMap_inr], fun j hj ↦ ?_⟩
  rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩
  · simp [finJoinTuple]
  · simp [simplexJoinMap_inr] at hj

theorem joinSeg_one_eq (m n : ℕ) {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (x₁ x₂ : iteratedJoin m A) (y : iteratedJoin n A) :
    joinSeg m n 1 x₁ y = joinSeg m n 1 x₂ y := by
  obtain ⟨⟨u₁, a₁⟩, rfl⟩ := surjective_simplexQuot m A x₁
  obtain ⟨⟨u₂, a₂⟩, rfl⟩ := surjective_simplexQuot m A x₂
  obtain ⟨⟨v, b⟩, rfl⟩ := surjective_simplexQuot n A y
  rw [joinSeg_simplexQuot, joinSeg_simplexQuot, simplexQuot_eq_iff]
  refine ⟨by
    apply StdSimplex.ext; apply Finsupp.ext; intro j
    rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩ <;>
      simp [simplexJoinMap_inl, simplexJoinMap_inr], fun j hj ↦ ?_⟩
  rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩
  · simp [simplexJoinMap_inl] at hj
  · simp [finJoinTuple]

@[simp, grind =]
theorem joinSeg_smul {G : Type*} (m n : ℕ) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [SMul G A] (g : G) (s : unitInterval)
    (x : iteratedJoin m A) (y : iteratedJoin n A) :
    joinSeg m n s (g • x) (g • y) = g • joinSeg m n s x y := by
  obtain ⟨⟨u, a⟩, rfl⟩ := surjective_simplexQuot m A x
  obtain ⟨⟨v, b⟩, rfl⟩ := surjective_simplexQuot n A y
  rw [← simplexQuot_smul, ← simplexQuot_smul, joinSeg_simplexQuot, joinSeg_simplexQuot,
    ← simplexQuot_smul]
  congr 2; ext j
  rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩ <;> simp [finJoinTuple]

private lemma continuous_joinSeg_of_finite (m n : ℕ) (A : Type u) [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] :
    Continuous (fun p : unitInterval × iteratedJoin m A × iteratedJoin n A ↦
      joinSeg m n p.1 p.2.1 p.2.2) := by
  have h0 : Continuous (fun r : (StdSimplex ℝ (Fin (m + 1)) × (Fin (m + 1) → A)) ×
      (unitInterval × (StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A))) ↦
        simplexQuot (m + n + 1) A
          (simplexJoinMap m n (r.2.1, r.1.1, r.2.2.1), finJoinTuple r.1.2 r.2.2.2)) := by
    have hDisc : Continuous (fun p : (Fin (m + 1) → A) × (Fin (n + 1) → A) ↦
        finJoinTuple p.1 p.2) := continuous_of_discreteTopology
    exact (continuous_simplexQuot (m + n + 1) A).comp
      (((continuous_simplexJoinMap m n).comp
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_fst.comp continuous_fst).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_snd))))).prodMk
        (hDisc.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have h2 : Continuous (fun r : iteratedJoin m A ×
      (unitInterval × (StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A))) ↦
        joinSeg m n r.2.1 r.1 (simplexQuot n A r.2.2)) :=
    (isQuotientMap_simplexQuot m A).continuous_lift_prod_left
      (h0.congr fun ⟨⟨u, a⟩, s, v, b⟩ ↦ (joinSeg_simplexQuot m n s u a v b).symm)
  have h1 : Continuous (fun q : (unitInterval × iteratedJoin m A) × iteratedJoin n A ↦
      joinSeg m n q.1.1 q.1.2 q.2) := by
    refine (isQuotientMap_simplexQuot n A).continuous_lift_prod_right ?_
    have hSwap : Continuous (fun q : (unitInterval × iteratedJoin m A) ×
        (StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A)) ↦
          (q.1.2, (q.1.1, q.2))) :=
      (continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact (h2.comp hSwap).congr fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  have hReassoc : Continuous (fun p : unitInterval × iteratedJoin m A × iteratedJoin n A ↦
      ((p.1, p.2.1), p.2.2)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  exact (h1.comp hReassoc).congr fun ⟨_, _, _⟩ ↦ rfl

private noncomputable def joinIteratedInvFun (m n : ℕ) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] (z : iteratedJoin (m + n + 1) A) :
    TopJoin (iteratedJoin m A) (iteratedJoin n A) :=
  let wa := Classical.choose (surjective_simplexQuot (m + n + 1) A z)
  let suv := Classical.choose (surjective_simplexJoinMap m n wa.1)
  seg suv.1 (simplexQuot m A (suv.2.1, fun i ↦ wa.2 (finJoinEquiv m n (.inl i))))
    (simplexQuot n A (suv.2.2, fun k ↦ wa.2 (finJoinEquiv m n (.inr k))))

private lemma joinIteratedInvFun_apply (m n : ℕ) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] (s : unitInterval) (u : StdSimplex ℝ (Fin (m + 1)))
    (v : StdSimplex ℝ (Fin (n + 1))) (ab : Fin (m + n + 2) → A) :
    joinIteratedInvFun m n (simplexQuot (m + n + 1) A (simplexJoinMap m n (s, u, v), ab)) =
      seg s (simplexQuot m A (u, fun i ↦ ab (finJoinEquiv m n (.inl i))))
        (simplexQuot n A (v, fun k ↦ ab (finJoinEquiv m n (.inr k)))) := by
  let wa := Classical.choose (surjective_simplexQuot (m + n + 1) A
    (simplexQuot (m + n + 1) A (simplexJoinMap m n (s, u, v), ab)))
  have hwa : simplexQuot (m + n + 1) A wa =
      simplexQuot (m + n + 1) A (simplexJoinMap m n (s, u, v), ab) :=
    Classical.choose_spec (surjective_simplexQuot (m + n + 1) A _)
  let suv := Classical.choose (surjective_simplexJoinMap m n wa.1)
  have hsuv : simplexJoinMap m n suv = wa.1 :=
    Classical.choose_spec (surjective_simplexJoinMap m n wa.1)
  change seg suv.1 (simplexQuot m A (suv.2.1, fun i ↦ wa.2 (finJoinEquiv m n (.inl i))))
    (simplexQuot n A (suv.2.2, fun k ↦ wa.2 (finJoinEquiv m n (.inr k)))) = _
  obtain ⟨hw_eq, hab⟩ := (simplexQuot_eq_iff (m + n + 1) wa.1 _ wa.2 ab).mp hwa
  have hjoin : simplexJoinMap m n suv = simplexJoinMap m n (s, u, v) := hsuv.trans hw_eq
  obtain ⟨s', u', v'⟩ := suv
  dsimp only at hjoin ⊢
  have hs_eq : s' = s := by
    ext
    have hsum1 : ∑ k : Fin (n + 1),
        (simplexJoinMap m n (s', u', v')).weights (finJoinEquiv m n (.inr k)) = (s' : ℝ) := by
      simp_rw [simplexJoinMap_inr, ← Finset.mul_sum, sum_weights_eq_one, mul_one]
    have hsum2 : ∑ k : Fin (n + 1),
        (simplexJoinMap m n (s, u, v)).weights (finJoinEquiv m n (.inr k)) = (s : ℝ) := by
      simp_rw [simplexJoinMap_inr, ← Finset.mul_sum, sum_weights_eq_one, mul_one]
    rw [← hsum1, hjoin, hsum2]
  subst hs_eq
  by_cases hs1 : s' = 1
  · subst hs1
    have hv_eq : v' = v := by
      apply StdSimplex.ext; apply Finsupp.ext; intro k
      have hk := congrArg (fun x ↦ x.weights (finJoinEquiv m n (.inr k))) hjoin
      simpa [simplexJoinMap_inr] using hk
    subst hv_eq
    have hr : simplexQuot n A (v', fun k ↦ wa.2 (finJoinEquiv m n (.inr k))) =
        simplexQuot n A (v', fun k ↦ ab (finJoinEquiv m n (.inr k))) :=
      (simplexQuot_eq_iff n v' v' _ _).mpr ⟨rfl, fun k hk ↦ hab (finJoinEquiv m n (.inr k))
        (by rw [hw_eq, simplexJoinMap_inr]; simpa using hk)⟩
    rw [seg_one, seg_one, hr]
  · have h1s : 0 < 1 - (s' : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr s'.2.2)
      (sub_ne_zero.mpr (fun h ↦ hs1 (Subtype.ext h.symm))).symm
    have hu_eq : u' = u := by
      apply StdSimplex.ext; apply Finsupp.ext; intro i
      have hi := congrArg (fun x ↦ x.weights (finJoinEquiv m n (.inl i))) hjoin
      simp only [simplexJoinMap_inl] at hi
      exact mul_left_cancel₀ h1s.ne' hi
    subst hu_eq
    have hl : simplexQuot m A (u', fun i ↦ wa.2 (finJoinEquiv m n (.inl i))) =
        simplexQuot m A (u', fun i ↦ ab (finJoinEquiv m n (.inl i))) :=
      (simplexQuot_eq_iff m u' u' _ _).mpr ⟨rfl, fun i hi ↦ hab (finJoinEquiv m n (.inl i))
        (by rw [hw_eq, simplexJoinMap_inl]; exact mul_pos h1s hi)⟩
    by_cases hs0 : s' = 0
    · subst hs0
      rw [seg_zero, seg_zero, hl]
    · have hs0' : 0 < (s' : ℝ) := lt_of_le_of_ne s'.2.1 (fun h ↦ hs0 (Subtype.ext h.symm))
      have hv_eq : v' = v := by
        apply StdSimplex.ext; apply Finsupp.ext; intro k
        have hk := congrArg (fun x ↦ x.weights (finJoinEquiv m n (.inr k))) hjoin
        simp only [simplexJoinMap_inr] at hk
        exact mul_left_cancel₀ hs0'.ne' hk
      subst hv_eq
      have hr : simplexQuot n A (v', fun k ↦ wa.2 (finJoinEquiv m n (.inr k))) =
          simplexQuot n A (v', fun k ↦ ab (finJoinEquiv m n (.inr k))) :=
        (simplexQuot_eq_iff n v' v' _ _).mpr ⟨rfl, fun k hk ↦ hab (finJoinEquiv m n (.inr k))
          (by rw [hw_eq, simplexJoinMap_inr]; exact mul_pos hs0' hk)⟩
      rw [hl, hr]

private lemma continuous_joinIteratedInvFun (m n : ℕ) (A : Type u) [TopologicalSpace A]
    [DiscreteTopology A] : Continuous (joinIteratedInvFun m n (A := A)) := by
  refine (isQuotientMap_simplexQuot (m + n + 1) A).continuous_iff.mpr ?_
  rw [continuous_prod_of_discrete_right]
  intro ab
  refine (isQuotientMap_simplexJoinMap m n).continuous_iff.mpr ?_
  have hBase : Continuous (fun suv : unitInterval × StdSimplex ℝ (Fin (m + 1)) ×
      StdSimplex ℝ (Fin (n + 1)) ↦
        seg suv.1
          (simplexQuot m A (suv.2.1, fun i ↦ ab (finJoinEquiv m n (.inl i))))
          (simplexQuot n A (suv.2.2, fun k ↦ ab (finJoinEquiv m n (.inr k))))) :=
    continuous_seg.comp (continuous_fst.prodMk
      (((continuous_simplexQuot m A).comp
          ((continuous_fst.comp continuous_snd).prodMk continuous_const)).prodMk
        ((continuous_simplexQuot n A).comp
          ((continuous_snd.comp continuous_snd).prodMk continuous_const))))
  exact hBase.congr fun ⟨s, u, v⟩ ↦ (joinIteratedInvFun_apply m n s u v ab).symm

/-- Canonical `G`-equivariant left inclusion `E_m A →_G E_{m+n+1} A` for nonempty discrete `A`. -/
noncomputable def joinInlEquivariant (G : Type*) (A : Type u) [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] [SMul G A] (m n : ℕ) :
    EquivariantMap G (iteratedJoin m A) (iteratedJoin (m + n + 1) A) where
  toContinuousMap :=
    let y₀ := simplexQuot n A (StdSimplex.single 0, fun _ ↦ Classical.arbitrary A)
    ⟨fun x ↦ joinSeg m n 0 x y₀,
      (isQuotientMap_simplexQuot m A).continuous_iff.mpr <| by
        have hDisc : Continuous (fun a : Fin (m + 1) → A ↦
            finJoinTuple a (fun _ : Fin (n + 1) ↦ Classical.arbitrary A)) :=
          continuous_of_discreteTopology
        have hBase : Continuous (fun ua : StdSimplex ℝ (Fin (m + 1)) × (Fin (m + 1) → A) ↦
            simplexQuot (m + n + 1) A
              (simplexJoinMap m n (0, ua.1, StdSimplex.single 0),
                finJoinTuple ua.2 (fun _ ↦ Classical.arbitrary A))) :=
          (continuous_simplexQuot (m + n + 1) A).comp
            (((continuous_simplexJoinMap m n).comp
                (continuous_const.prodMk (continuous_fst.prodMk continuous_const))).prodMk
              (hDisc.comp continuous_snd))
        exact hBase.congr fun ⟨u, a⟩ ↦ (joinSeg_simplexQuot m n 0 u a _ _).symm⟩
  map_smul' g x := by
    let y₀ := simplexQuot n A (StdSimplex.single 0, fun _ ↦ Classical.arbitrary A)
    change joinSeg m n 0 (g • x) y₀ = g • joinSeg m n 0 x y₀
    rw [← joinSeg_smul, joinSeg_zero_eq]

/-- Canonical `G`-equivariant right inclusion `E_n A →_G E_{m+n+1} A` for nonempty discrete `A`. -/
noncomputable def joinInrEquivariant (G : Type*) (A : Type u) [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] [SMul G A] (m n : ℕ) :
    EquivariantMap G (iteratedJoin n A) (iteratedJoin (m + n + 1) A) where
  toContinuousMap :=
    let x₀ := simplexQuot m A (StdSimplex.single 0, fun _ ↦ Classical.arbitrary A)
    ⟨fun y ↦ joinSeg m n 1 x₀ y,
      (isQuotientMap_simplexQuot n A).continuous_iff.mpr <| by
        have hDisc : Continuous (fun b : Fin (n + 1) → A ↦
            finJoinTuple (fun _ : Fin (m + 1) ↦ Classical.arbitrary A) b) :=
          continuous_of_discreteTopology
        have hBase : Continuous (fun vb : StdSimplex ℝ (Fin (n + 1)) × (Fin (n + 1) → A) ↦
            simplexQuot (m + n + 1) A
              (simplexJoinMap m n (1, StdSimplex.single 0, vb.1),
                finJoinTuple (fun _ ↦ Classical.arbitrary A) vb.2)) :=
          (continuous_simplexQuot (m + n + 1) A).comp
            (((continuous_simplexJoinMap m n).comp
                (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).prodMk
              (hDisc.comp continuous_snd))
        exact hBase.congr fun ⟨v, b⟩ ↦ (joinSeg_simplexQuot m n 1 _ _ v b).symm⟩
  map_smul' g y := by
    let x₀ := simplexQuot m A (StdSimplex.single 0, fun _ ↦ Classical.arbitrary A)
    change joinSeg m n 1 x₀ (g • y) = g • joinSeg m n 1 x₀ y
    rw [← joinSeg_smul, joinSeg_one_eq]

theorem joinSeg_zero_eq_joinInlEquivariant (G : Type*) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] [SMul G A] (m n : ℕ) (x : iteratedJoin m A)
    (y : iteratedJoin n A) :
    joinSeg m n 0 x y = joinInlEquivariant G A m n x :=
  joinSeg_zero_eq m n x y _

theorem joinSeg_one_eq_joinInrEquivariant (G : Type*) {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] [SMul G A] (m n : ℕ) (x : iteratedJoin m A)
    (y : iteratedJoin n A) :
    joinSeg m n 1 x y = joinInrEquivariant G A m n y :=
  joinSeg_one_eq m n x _ y

/-- For a finite discrete `G`-space `A`, `TopJoin (E_m A) (E_n A)` is `G`-equivariantly
homeomorphic to `E_{m+n+1} A`. -/
noncomputable def joinIteratedEquivariantHomeomorph (G : Type*) (A : Type u)
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [SMul G A] (m n : ℕ) :
    EquivariantHomeomorph G (TopJoin (iteratedJoin m A) (iteratedJoin n A))
      (iteratedJoin (m + n + 1) A) := by
  classical
  by_cases hA : Nonempty A
  · let fwd : EquivariantMap G (TopJoin (iteratedJoin m A) (iteratedJoin n A))
        (iteratedJoin (m + n + 1) A) :=
      TopJoin.equivariantDesc (joinInlEquivariant G A m n) (joinInrEquivariant G A m n)
        ⟨fun p ↦ joinSeg m n p.1 p.2.1 p.2.2, continuous_joinSeg_of_finite m n A⟩
        (fun x y ↦ joinSeg_zero_eq m n x y _)
        (fun x y ↦ joinSeg_one_eq m n x _ y)
        (fun g s x y ↦ joinSeg_smul m n g s x y)
    refine
      { toHomeomorph :=
          { toFun := fwd
            invFun := joinIteratedInvFun m n
            left_inv := fun z ↦ by
              obtain ⟨a₀⟩ := hA
              induction z using TopJoin.ind with
              | hinl x =>
                  let hy := simplexQuot n A (StdSimplex.single 0, fun _ ↦ a₀)
                  rw [← seg_zero x hy]
                  obtain ⟨⟨u, a⟩, rfl⟩ := surjective_simplexQuot m A x
                  change joinIteratedInvFun m n
                    (joinSeg m n 0 (simplexQuot m A (u, a)) hy) = _
                  rw [joinSeg_simplexQuot, joinIteratedInvFun_apply, seg_zero, seg_zero]
                  have hl : (fun i ↦ finJoinTuple a (fun _ ↦ a₀) (finJoinEquiv m n (.inl i))) =
                      a := by ext i; simp [finJoinTuple]
                  rw [hl]
              | hinr y =>
                  let hx := simplexQuot m A (StdSimplex.single 0, fun _ ↦ a₀)
                  rw [← seg_one hx y]
                  obtain ⟨⟨v, b⟩, rfl⟩ := surjective_simplexQuot n A y
                  change joinIteratedInvFun m n
                    (joinSeg m n 1 hx (simplexQuot n A (v, b))) = _
                  rw [joinSeg_simplexQuot, joinIteratedInvFun_apply, seg_one, seg_one]
                  have hr : (fun k ↦ finJoinTuple (fun _ ↦ a₀) b (finJoinEquiv m n (.inr k))) =
                      b := by ext k; simp [finJoinTuple]
                  rw [hr]
              | hseg s x y =>
                  obtain ⟨⟨u, a⟩, rfl⟩ := surjective_simplexQuot m A x
                  obtain ⟨⟨v, b⟩, rfl⟩ := surjective_simplexQuot n A y
                  change joinIteratedInvFun m n
                    (joinSeg m n s (simplexQuot m A (u, a)) (simplexQuot n A (v, b))) = _
                  rw [joinSeg_simplexQuot, joinIteratedInvFun_apply]
                  have hl : (fun i ↦ finJoinTuple a b (finJoinEquiv m n (.inl i))) = a := by
                    ext i; simp [finJoinTuple]
                  have hr : (fun k ↦ finJoinTuple a b (finJoinEquiv m n (.inr k))) = b := by
                    ext k; simp [finJoinTuple]
                  rw [hl, hr]
            right_inv := fun z ↦ by
              obtain ⟨⟨w, ab⟩, rfl⟩ := surjective_simplexQuot (m + n + 1) A z
              obtain ⟨⟨s, u, v⟩, rfl⟩ := surjective_simplexJoinMap m n w
              rw [joinIteratedInvFun_apply]
              change joinSeg m n s _ _ = _
              rw [joinSeg_simplexQuot]
              congr 2; ext j
              rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩ <;> simp [finJoinTuple]
            continuous_toFun := fwd.continuous
            continuous_invFun := continuous_joinIteratedInvFun m n A }
        map_smul' := fwd.map_smul }
  · rw [not_nonempty_iff] at hA
    have hL : IsEmpty (iteratedJoin m A) := isEmpty_iteratedJoin_of_isEmpty m A
    have hR : IsEmpty (iteratedJoin n A) := isEmpty_iteratedJoin_of_isEmpty n A
    have hDom : IsEmpty (TopJoin (iteratedJoin m A) (iteratedJoin n A)) :=
      ⟨fun z ↦ by
        induction z using TopJoin.ind with
        | hinl x => exact hL.false x
        | hinr y => exact hR.false y
        | hseg _ x _ => exact hL.false x⟩
    have hCod : IsEmpty (iteratedJoin (m + n + 1) A) :=
      isEmpty_iteratedJoin_of_isEmpty (m + n + 1) A
    exact
      { toHomeomorph :=
          { toFun := isEmptyElim
            invFun := isEmptyElim
            left_inv := isEmptyElim
            right_inv := isEmptyElim
            continuous_toFun := continuous_of_discreteTopology
            continuous_invFun := continuous_of_discreteTopology }
        map_smul' := fun _ z ↦ isEmptyElim z }

private noncomputable def mapIteratedJoinDiscrete {A B : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] (f : A → B) :
    (k : ℕ) → C(iteratedJoin k A, iteratedJoin k B)
  | 0 =>
      have : DiscreteTopology (iteratedJoin 0 A) := ‹DiscreteTopology A›
      ContinuousMap.mk f continuous_of_discreteTopology
  | k + 1 =>
      TopJoin.desc
        ((ContinuousMap.mk inl continuous_inl).comp (mapIteratedJoinDiscrete f k))
        (ContinuousMap.mk (inr ∘ f) continuous_of_discreteTopology)
        ⟨fun p ↦ seg p.1 (mapIteratedJoinDiscrete f k p.2.1) (f p.2.2),
          continuous_seg.comp (continuous_fst.prodMk
            (((mapIteratedJoinDiscrete f k).continuous.comp
              (continuous_fst.comp continuous_snd)).prodMk
              ((continuous_of_discreteTopology (f := f)).comp
                (continuous_snd.comp continuous_snd))))⟩
        (fun _ _ ↦ seg_zero _ _) (fun _ _ ↦ seg_one _ _)

private lemma mapIteratedJoinDiscrete_simplexQuot {A B : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] (f : A → B) (k : ℕ)
    (w : StdSimplex ℝ (Fin (k + 1))) (a : Fin (k + 1) → A) :
    mapIteratedJoinDiscrete f k (simplexQuot k A (w, a)) =
      simplexQuot k B (w, f ∘ a) := by
  induction k with
  | zero =>
      rw [simplexQuot_zero, simplexQuot_zero]
      rfl
  | succ k ih =>
      obtain ⟨⟨s, u⟩, rfl⟩ := surjective_simplexConeMap k w
      rw [simplexQuot_simplexConeMap, simplexQuot_simplexConeMap]
      change seg s (mapIteratedJoinDiscrete f k (simplexQuot k A (u, a ∘ Fin.castSucc)))
        (f (a (Fin.last (k + 1)))) = _
      rw [ih]
      rfl

private lemma continuous_factor_finset {K : Type v} [TopologicalSpace K] (k : ℕ)
    {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (F : Finset A) (hF : Nonempty ↥F) (φ : C(K, iteratedJoin k A))
    (hφ : ∀ (x : K) (j : Fin (k + 1)),
      0 < iteratedWeight k j (φ x) → ∃ a₀ ∈ F, φ x ∈ openStar k a₀ j) :
    ∃ ψ : C(K, iteratedJoin k ↥F),
      ∀ x : K, mapIteratedJoinDiscrete Subtype.val k (ψ x) = φ x := by
  classical
  obtain ⟨f₀⟩ := hF
  let retr : A → ↥F := fun a ↦ if ha : a ∈ F then ⟨a, ha⟩ else f₀
  refine ⟨(mapIteratedJoinDiscrete retr k).comp φ, fun x ↦ ?_⟩
  obtain ⟨⟨w, a⟩, hx⟩ := surjective_simplexQuot k A (φ x)
  change mapIteratedJoinDiscrete Subtype.val k (mapIteratedJoinDiscrete retr k (φ x)) = φ x
  rw [← hx, mapIteratedJoinDiscrete_simplexQuot, mapIteratedJoinDiscrete_simplexQuot]
  refine (simplexQuot_eq_iff k w w _ a).mpr ⟨rfl, fun j hj ↦ ?_⟩
  have hj' : 0 < iteratedWeight k j (φ x) := by rw [← hx, iteratedWeight_simplexQuot]; exact hj
  obtain ⟨a₀, ha₀F, hmem⟩ := hφ x j hj'
  rw [← hx, mem_openStar_simplexQuot_iff] at hmem
  have hajF : a j ∈ F := hmem.2.symm ▸ ha₀F
  simp [retr, hajF]

/-- For arbitrary discrete `A`, compact spaces `K₁, K₂`, and continuous maps `φ₁ : C(K₁, E_m A)`
and `φ₂ : C(K₂, E_n A)`, the join concatenation `(s, x₁, x₂) ↦ joinSeg m n s (φ₁ x₁) (φ₂ x₂)` is
continuous on `[0, 1] × K₁ × K₂`. -/
theorem continuous_joinIterated_seg_of_compact {K₁ K₂ : Type v} [TopologicalSpace K₁]
    [TopologicalSpace K₂] [CompactSpace K₁] [CompactSpace K₂] (m n : ℕ)
    {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (φ₁ : C(K₁, iteratedJoin m A)) (φ₂ : C(K₂, iteratedJoin n A)) :
    Continuous (fun p : unitInterval × K₁ × K₂ ↦
      joinSeg m n p.1 (φ₁ p.2.1) (φ₂ p.2.2)) := by
  classical
  by_cases hK : Nonempty K₁ ∧ Nonempty K₂
  · obtain ⟨⟨x₁₀⟩, ⟨x₂₀⟩⟩ := hK
    have hA : Nonempty A := by
      obtain ⟨⟨_, a⟩, -⟩ := surjective_simplexQuot m A (φ₁ x₁₀)
      exact ⟨a 0⟩
    obtain ⟨a₀⟩ := hA
    obtain ⟨F₁, hF₁⟩ := exists_finset_of_continuous_iteratedJoin m φ₁
    obtain ⟨F₂, hF₂⟩ := exists_finset_of_continuous_iteratedJoin n φ₂
    obtain ⟨F, hF_ne, hF₁', hF₂'⟩ :
        ∃ F : Finset A, Nonempty ↥F ∧
          (∀ (x : K₁) (j : Fin (m + 1)),
            0 < iteratedWeight m j (φ₁ x) → ∃ a ∈ F, φ₁ x ∈ openStar m a j) ∧
          (∀ (x : K₂) (j : Fin (n + 1)),
            0 < iteratedWeight n j (φ₂ x) → ∃ a ∈ F, φ₂ x ∈ openStar n a j) :=
      ⟨insert a₀ (F₁ ∪ F₂), ⟨⟨a₀, Finset.mem_insert_self a₀ _⟩⟩,
        fun x j hj ↦ by
          obtain ⟨a, ha, hm⟩ := hF₁ x j hj
          exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left _ ha), hm⟩,
        fun x j hj ↦ by
          obtain ⟨a, ha, hm⟩ := hF₂ x j hj
          exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_right _ ha), hm⟩⟩
    obtain ⟨ψ₁, hψ₁⟩ := continuous_factor_finset m F hF_ne φ₁ hF₁'
    obtain ⟨ψ₂, hψ₂⟩ := continuous_factor_finset n F hF_ne φ₂ hF₂'
    have hProd : Continuous (fun p : unitInterval × K₁ × K₂ ↦
        (p.1, ψ₁ p.2.1, ψ₂ p.2.2)) :=
      continuous_fst.prodMk
        ((ψ₁.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (ψ₂.continuous.comp (continuous_snd.comp continuous_snd)))
    have hComp := (mapIteratedJoinDiscrete (Subtype.val : ↥F → A) (m + n + 1)).continuous.comp
      ((continuous_joinSeg_of_finite m n ↥F).comp hProd)
    refine hComp.congr fun ⟨s, x₁, x₂⟩ ↦ ?_
    obtain ⟨⟨u, a⟩, hu⟩ := surjective_simplexQuot m ↥F (ψ₁ x₁)
    obtain ⟨⟨v, b⟩, hv⟩ := surjective_simplexQuot n ↥F (ψ₂ x₂)
    change mapIteratedJoinDiscrete (Subtype.val : ↥F → A) (m + n + 1)
      (joinSeg m n s (ψ₁ x₁) (ψ₂ x₂)) = joinSeg m n s (φ₁ x₁) (φ₂ x₂)
    rw [← hψ₁ x₁, ← hψ₂ x₂, ← hu, ← hv, mapIteratedJoinDiscrete_simplexQuot,
      mapIteratedJoinDiscrete_simplexQuot, joinSeg_simplexQuot,
      joinSeg_simplexQuot, mapIteratedJoinDiscrete_simplexQuot]
    congr 2; ext j
    rcases (finJoinEquiv m n).surjective j with ⟨i | k, rfl⟩ <;> simp [finJoinTuple]
  · rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hK
    rcases hK with h1 | h2
    · have : IsEmpty (unitInterval × K₁ × K₂) := ⟨fun p ↦ h1.false p.2.1⟩
      exact continuous_of_discreteTopology
    · have : IsEmpty (unitInterval × K₁ × K₂) := ⟨fun p ↦ h2.false p.2.2⟩
      exact continuous_of_discreteTopology

end TopJoin
