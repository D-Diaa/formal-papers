module

public import PaperLib.Topology.BorsukUlam.ClassicalLevel
public import PaperLib.Topology.BorsukUlam.QuaternionicHopf
public import PaperLib.Topology.BorsukUlam.TopologicalJoin

/-!
# Equivariant Sphere-Join Homeomorphisms and Dai–Lam–Milgram Stable Levels

This module bridges Dai–Lam–Milgram iterated joins and stable equivariant levels (`TopJoin`,
`TopJoin.iteratedJoin`, `TopJoin.iteratedJoinWith`, `levelA`, `slevelA`) with classical antipodal
Euclidean spheres (`AntipodalSphere`), Dai–Lam classical sphere levels (`classicalLevel`), and
quaternionic-involutive complex projective spaces (`ComplexProjectiveQuat`).

## Main declarations

- `TopJoin.instCompactSpace`, `TopJoin.instCompactSpaceIteratedJoinWith`: compactness of topological
  joins and iterated right-joins of compact spaces.
- `topJoinZMod2EquivariantHomeomorphSphere`, `iteratedJoinZMod2EquivariantHomeomorphSphere`,
  `sphereEquivariantHomeomorphIteratedJoinZMod2`, `sphereToIteratedJoin`,
  `iteratedJoinWithZMod2SphereHomeomorph`: explicit $\mathbb{Z}/2\mathbb{Z}$-equivariant
  homeomorphisms $S^{n-1} * \mathbb{Z}/2\mathbb{Z} \cong_{\mathbb{Z}/2\mathbb{Z}} S^n$,
  $*^k(\mathbb{Z}/2\mathbb{Z}) \cong_{\mathbb{Z}/2\mathbb{Z}} S^k$, and
  $S^{m-1} *_q \mathbb{Z}/2\mathbb{Z} \cong_{\mathbb{Z}/2\mathbb{Z}} S^{m+q-1}$.
- `restrictionHitsConstant_iteratedJoin_zmod2_iff_sphere_right`,
  `isEmpty_equivariantHomotopyClasses_iteratedJoin_zmod2_succ`,
  `slevelA_zmod2_eq_levelA_of_gJoinDestabilizes`, `levelA_zmod2_eq_classicalLevel`: subgroup
  constant-hit transfer between $*^k(\mathbb{Z}/2\mathbb{Z})$ and $S^k$, Borsuk–Ulam non-existence
  between $*^{q+1}(\mathbb{Z}/2\mathbb{Z})$ and $*^q(\mathbb{Z}/2\mathbb{Z})$, join-destabilization
  equality $\mathrm{slevel}_{\mathbb{Z}/2} = \mathrm{level}_{\mathbb{Z}/2}$, and agreement of
  $\mathrm{level}_{\mathbb{Z}/2}(X)$ with `classicalLevel X` on nonempty
  $\mathbb{Z}/2\mathbb{Z}$-spaces.
- `levelA_zmod2_antipodalSphere`, `slevelA_zmod2_antipodalSphere`,
  `levelA_zmod2_complexProjectiveQuat_one`, `slevelA_zmod2_complexProjectiveQuat_one`: exact
  evaluations $\mathrm{slevel}_{\mathbb{Z}/2}(S^m) = \mathrm{level}_{\mathbb{Z}/2}(S^m) = m + 1$
  in all dimensions and $\mathrm{slevel}_{\mathbb{Z}/2}(\mathbb{CP}^1) =
  \mathrm{level}_{\mathbb{Z}/2}(\mathbb{CP}^1) = 3$.
-/

@[expose] public section

universe u

/-! ### Compactness of topological joins and equivariant join-suspension homeomorphisms -/

namespace TopJoin

/-- The topological join `TopJoin X Y` of two compact spaces `X` and `Y` is compact, as a quotient
of the compact disjoint union `X ⊕ (Y ⊕ (unitInterval × X × Y))`. -/
instance instCompactSpace {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] : CompactSpace (TopJoin X Y) :=
  @Quotient.compactSpace (Raw X Y) _ (setoid X Y) inferInstance

/-- The $q$-fold right-join `TopJoin.iteratedJoinWith q A X` of compact spaces `A` and `X` is
compact for every $q \in \mathbb{N}$. -/
instance instCompactSpaceIteratedJoinWith (q : ℕ) (A X : Type u)
    [TopologicalSpace A] [TopologicalSpace X] [instCA : CompactSpace A] [instCX : CompactSpace X] :
    CompactSpace (iteratedJoinWith q A X) :=
  match q with
  | 0 => instCX
  | q + 1 => @TopJoin.instCompactSpace _ A _ _ (instCompactSpaceIteratedJoinWith q A X) instCA

end TopJoin

section SphereJoinHomeomorph

open unitInterval

/-- Continuous segment parameterization `I × S^{n-1} × ℤ/2 → S^n` sending `(t, u, g)` to
`(t * zmod2Sign g, √(1 - t²) • u)`. -/
noncomputable def topJoinZMod2SphereSeg (n : ℕ) :
    C(I × AntipodalSphere n × Multiplicative (ZMod 2), AntipodalSphere (n + 1)) where
  toFun p :=
    ⟨AntipodalSphere.euclideanCons ((p.1 : ℝ) * zmod2Sign p.2.2)
        (Real.sqrt (1 - (p.1 : ℝ) ^ 2) • p.2.1.1), by
      rw [AntipodalSphere.mem_sphere_iff_sum_sq, AntipodalSphere.sum_sq_euclideanCons]
      have ht_sq : (p.1 : ℝ) ^ 2 ≤ 1 := by
        nlinarith [unitInterval.nonneg p.1, unitInterval.le_one p.1]
      have hnonneg : 0 ≤ 1 - (p.1 : ℝ) ^ 2 := sub_nonneg.mpr ht_sq
      have hsum :
          ∑ i : Fin n, ((Real.sqrt (1 - (p.1 : ℝ) ^ 2) • p.2.1.1) i) ^ 2 =
            1 - (p.1 : ℝ) ^ 2 := by
        calc
          ∑ i : Fin n, ((Real.sqrt (1 - (p.1 : ℝ) ^ 2) • p.2.1.1) i) ^ 2
              = ∑ i : Fin n, (Real.sqrt (1 - (p.1 : ℝ) ^ 2)) ^ 2 * (p.2.1.1 i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
          _ = (Real.sqrt (1 - (p.1 : ℝ) ^ 2)) ^ 2 * ∑ i : Fin n, (p.2.1.1 i) ^ 2 :=
            (Finset.mul_sum Finset.univ _ _).symm
          _ = 1 - (p.1 : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hnonneg, AntipodalSphere.sum_sq_val p.2.1, mul_one]
      rw [hsum, mul_pow, zmod2Sign_sq]
      ring⟩
  continuous_toFun := by
    have ht : Continuous (fun p : I × AntipodalSphere n × Multiplicative (ZMod 2) ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hg : Continuous (fun p : I × AntipodalSphere n × Multiplicative (ZMod 2) ↦
        zmod2Sign p.2.2) :=
      (continuous_of_discreteTopology (f := zmod2Sign)).comp (continuous_snd.comp continuous_snd)
    have hu : Continuous (fun p : I × AntipodalSphere n × Multiplicative (ZMod 2) ↦ p.2.1.1) :=
      AntipodalSphere.continuous_val.comp (continuous_fst.comp continuous_snd)
    refine Continuous.subtype_mk ?_ _
    exact AntipodalSphere.continuous_euclideanCons (ht.mul hg)
      ((Real.continuous_sqrt.comp (continuous_const.sub (ht.pow 2))).smul hu)

/-- Underlying vector of `topJoinZMod2SphereSeg n (t, u, g)` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[simp, grind =]
theorem topJoinZMod2SphereSeg_val (n : ℕ) (t : I) (u : AntipodalSphere n)
    (g : Multiplicative (ZMod 2)) :
    (topJoinZMod2SphereSeg n (t, u, g)).1 =
      AntipodalSphere.euclideanCons ((t : ℝ) * zmod2Sign g)
        (Real.sqrt (1 - (t : ℝ) ^ 2) • u.1) :=
  rfl

/-- At `t = 0`, `topJoinZMod2SphereSeg n (0, u, g)` agrees with `sphereInl n u`. -/
@[simp, grind =]
theorem topJoinZMod2SphereSeg_zero (n : ℕ) (u : AntipodalSphere n)
    (g : Multiplicative (ZMod 2)) :
    topJoinZMod2SphereSeg n (0, u, g) = sphereInl n u := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- At `t = 1`, `topJoinZMod2SphereSeg n (1, u, g)` agrees with `sphereInr n g`. -/
@[simp, grind =]
theorem topJoinZMod2SphereSeg_one (n : ℕ) (u : AntipodalSphere n)
    (g : Multiplicative (ZMod 2)) :
    topJoinZMod2SphereSeg n (1, u, g) = sphereInr n g := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- `topJoinZMod2SphereSeg n` is equivariant with respect to the diagonal action of
`Multiplicative (ZMod 2)`. -/
theorem topJoinZMod2SphereSeg_smul (n : ℕ) (h : Multiplicative (ZMod 2)) (t : I)
    (u : AntipodalSphere n) (g : Multiplicative (ZMod 2)) :
    topJoinZMod2SphereSeg n (t, h • u, h • g) = h • topJoinZMod2SphereSeg n (t, u, g) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [topJoinZMod2SphereSeg_val, AntipodalSphere.euclideanCons_zero,
      AntipodalSphere.val_smul_apply, smul_eq_mul, zmod2Sign_mul]
    ring
  · simp only [topJoinZMod2SphereSeg_val, AntipodalSphere.euclideanCons_succ,
      AntipodalSphere.val_smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant join-suspension map
$S^{n-1} * \mathbb{Z}/2\mathbb{Z} \to_{\mathbb{Z}/2\mathbb{Z}} S^n$ induced by
`TopJoin.equivariantDesc`. -/
noncomputable def topJoinZMod2ToSphere (n : ℕ) :
    EquivariantMap (Multiplicative (ZMod 2))
      (TopJoin (AntipodalSphere n) (Multiplicative (ZMod 2))) (AntipodalSphere (n + 1)) :=
  TopJoin.equivariantDesc (sphereInl n) (sphereInr n) (topJoinZMod2SphereSeg n)
    (topJoinZMod2SphereSeg_zero n) (topJoinZMod2SphereSeg_one n) (topJoinZMod2SphereSeg_smul n)

theorem topJoinZMod2ToSphere_def (n : ℕ) :
    topJoinZMod2ToSphere n =
      TopJoin.equivariantDesc (sphereInl n) (sphereInr n) (topJoinZMod2SphereSeg n)
        (topJoinZMod2SphereSeg_zero n) (topJoinZMod2SphereSeg_one n)
        (topJoinZMod2SphereSeg_smul n) :=
  rfl

/-- `topJoinZMod2ToSphere n` sends left-endpoint points `TopJoin.inl u` to `sphereInl n u`. -/
@[simp, grind =]
theorem topJoinZMod2ToSphere_inl (n : ℕ) (u : AntipodalSphere n) :
    topJoinZMod2ToSphere n (TopJoin.inl u) = sphereInl n u :=
  rfl

/-- `topJoinZMod2ToSphere n` sends right-endpoint points `TopJoin.inr g` to `sphereInr n g`. -/
@[simp, grind =]
theorem topJoinZMod2ToSphere_inr (n : ℕ) (g : Multiplicative (ZMod 2)) :
    topJoinZMod2ToSphere n (TopJoin.inr g) = sphereInr n g :=
  rfl

/-- `topJoinZMod2ToSphere n` sends join segments `TopJoin.seg t u g` to
`topJoinZMod2SphereSeg n (t, u, g)`. -/
@[simp, grind =]
theorem topJoinZMod2ToSphere_seg (n : ℕ) (t : I) (u : AntipodalSphere n)
    (g : Multiplicative (ZMod 2)) :
    topJoinZMod2ToSphere n (TopJoin.seg t u g) = topJoinZMod2SphereSeg n (t, u, g) :=
  rfl

private lemma topJoin_trichotomy {X Y : Type u} (z : TopJoin X Y) :
    (∃ x : X, z = TopJoin.inl x) ∨ (∃ y : Y, z = TopJoin.inr y) ∨
      (∃ (t : I) (x : X) (y : Y), 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ z = TopJoin.seg t x y) := by
  induction z using TopJoin.ind with
  | hinl x => exact Or.inl ⟨x, rfl⟩
  | hinr y => exact Or.inr (Or.inl ⟨y, rfl⟩)
  | hseg t x y =>
    by_cases ht0 : t = 0
    · subst ht0
      exact Or.inl ⟨x, TopJoin.seg_zero x y⟩
    · by_cases ht1 : t = 1
      · subst ht1
        exact Or.inr (Or.inl ⟨y, TopJoin.seg_one x y⟩)
      · have ht_pos : 0 < (t : ℝ) :=
          lt_of_le_of_ne (unitInterval.nonneg t) fun h ↦ ht0 (Subtype.ext h.symm)
        have ht_lt : (t : ℝ) < 1 :=
          lt_of_le_of_ne (unitInterval.le_one t) fun h ↦ ht1 (Subtype.ext h)
        exact Or.inr (Or.inr ⟨t, x, y, ht_pos, ht_lt, rfl⟩)

private lemma zmod2Sign_realSignToZMod2_eq_of_abs_eq_one {a : ℝ} (ha : |a| = 1) :
    zmod2Sign (realSignToZMod2 a) = a := by
  calc
    zmod2Sign (realSignToZMod2 a)
        = zmod2Sign (realSignToZMod2 a) * |a| := by rw [ha, mul_one]
    _ = zmod2Sign (realSignToZMod2 a) * (zmod2Sign (realSignToZMod2 a) * a) := by
      rw [zmod2Sign_realSignToZMod2]
    _ = (zmod2Sign (realSignToZMod2 a)) ^ 2 * a := by ring
    _ = a := by rw [zmod2Sign_sq, one_mul]

private lemma abs_mul_zmod2Sign_realSignToZMod2 (a : ℝ) :
    |a| * zmod2Sign (realSignToZMod2 a) = a := by
  calc
    |a| * zmod2Sign (realSignToZMod2 a)
        = zmod2Sign (realSignToZMod2 a) * (zmod2Sign (realSignToZMod2 a) * a) := by
          rw [zmod2Sign_realSignToZMod2, mul_comm]
    _ = (zmod2Sign (realSignToZMod2 a)) ^ 2 * a := by ring
    _ = a := by rw [zmod2Sign_sq, one_mul]

/-- Bijectivity of `topJoinZMod2ToSphere n : S^{n-1} * ℤ/2 → S^n` for every $n \in \mathbb{N}$. -/
theorem bijective_topJoinZMod2ToSphere (n : ℕ) :
    Function.Bijective (topJoinZMod2ToSphere n) := by
  constructor
  · intro z₁ z₂ heq
    have h0 : (topJoinZMod2ToSphere n z₁).1 0 = (topJoinZMod2ToSphere n z₂).1 0 :=
      congrArg (fun y : AntipodalSphere (n + 1) ↦ y.1 0) heq
    have hsucc : ∀ j : Fin n,
        (topJoinZMod2ToSphere n z₁).1 j.succ = (topJoinZMod2ToSphere n z₂).1 j.succ :=
      fun j ↦ congrArg (fun y : AntipodalSphere (n + 1) ↦ y.1 j.succ) heq
    rcases topJoin_trichotomy z₁ with ⟨u₁, rfl⟩ | ⟨g₁, rfl⟩ | ⟨t₁, u₁, g₁, ht₁0, ht₁1, rfl⟩ <;>
      rcases topJoin_trichotomy z₂ with ⟨u₂, rfl⟩ | ⟨g₂, rfl⟩ | ⟨t₂, u₂, g₂, ht₂0, ht₂1, rfl⟩
    · congr 1; ext j; simpa using hsucc j
    · have habs : |(0 : ℝ)| = |zmod2Sign g₂| := by
        simpa using congrArg abs h0
      rw [abs_zero, abs_zmod2Sign] at habs
      exact False.elim (zero_ne_one habs)
    · have habs : |(0 : ℝ)| = |(t₂ : ℝ) * zmod2Sign g₂| := by
        simpa using congrArg abs h0
      rw [abs_zero, abs_mul, abs_of_pos ht₂0, abs_zmod2Sign, mul_one] at habs
      linarith
    · have habs : |zmod2Sign g₁| = |(0 : ℝ)| := by
        simpa using congrArg abs h0
      rw [abs_zmod2Sign, abs_zero] at habs
      exact False.elim (one_ne_zero habs)
    · congr 1
      exact zmod2Sign_injective (by simpa using h0)
    · have habs : |zmod2Sign g₁| = |(t₂ : ℝ) * zmod2Sign g₂| := by
        simpa using congrArg abs h0
      rw [abs_zmod2Sign, abs_mul, abs_of_pos ht₂0, abs_zmod2Sign, mul_one] at habs
      linarith
    · have habs : |(t₁ : ℝ) * zmod2Sign g₁| = |(0 : ℝ)| := by
        simpa using congrArg abs h0
      rw [abs_mul, abs_of_pos ht₁0, abs_zmod2Sign, mul_one, abs_zero] at habs
      linarith
    · have habs : |(t₁ : ℝ) * zmod2Sign g₁| = |zmod2Sign g₂| := by
        simpa using congrArg abs h0
      rw [abs_mul, abs_of_pos ht₁0, abs_zmod2Sign, mul_one, abs_zmod2Sign] at habs
      linarith
    · have ht_eq_val : (t₁ : ℝ) = (t₂ : ℝ) := by
        have habs : |(t₁ : ℝ) * zmod2Sign g₁| = |(t₂ : ℝ) * zmod2Sign g₂| := by
          simpa using congrArg abs h0
        simpa [abs_mul, abs_of_pos ht₁0, abs_of_pos ht₂0] using habs
      have ht_eq : t₁ = t₂ := Subtype.ext ht_eq_val
      subst ht_eq
      have hhead : (t₁ : ℝ) * zmod2Sign g₁ = (t₁ : ℝ) * zmod2Sign g₂ := by simpa using h0
      have hg_eq : g₁ = g₂ :=
        zmod2Sign_injective (mul_left_cancel₀ (ne_of_gt ht₁0) hhead)
      subst hg_eq
      have hsqrt_pos : 0 < Real.sqrt (1 - (t₁ : ℝ) ^ 2) :=
        Real.sqrt_pos_of_pos (by nlinarith [ht₁0, ht₁1])
      have hu_eq : u₁ = u₂ := by
        ext j
        have hj : Real.sqrt (1 - (t₁ : ℝ) ^ 2) * u₁.1 j =
            Real.sqrt (1 - (t₁ : ℝ) ^ 2) * u₂.1 j := by
          simpa [PiLp.smul_apply, smul_eq_mul] using hsucc j
        exact mul_left_cancel₀ (ne_of_gt hsqrt_pos) hj
      rw [hu_eq]
  · intro y
    have hnorm_sq := AntipodalSphere.head_sq_add_norm_tail_sq y
    have habs_le : |y.1 0| ≤ 1 := AntipodalSphere.abs_apply_le_one y 0
    rcases eq_or_lt_of_le habs_le with habs_eq | habs_lt
    · have hhead_sq : (y.1 0) ^ 2 = 1 := by
        rw [← sq_abs, habs_eq, one_pow]
      have htail_sq : ‖AntipodalSphere.euclideanTail y.1‖ ^ 2 = 0 := by linarith
      have htail_zero : AntipodalSphere.euclideanTail y.1 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp htail_sq)
      refine ⟨TopJoin.inr (realSignToZMod2 (y.1 0)), ?_⟩
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change zmod2Sign (realSignToZMod2 (y.1 0)) = y.1 0
        exact zmod2Sign_realSignToZMod2_eq_of_abs_eq_one habs_eq
      · have hj : AntipodalSphere.euclideanTail y.1 j = 0 := by rw [htail_zero]; rfl
        simpa using hj.symm
    · have h1_sub_pos : 0 < 1 - (y.1 0) ^ 2 := by
        have hsq_lt : (y.1 0) ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (y.1 0), habs_lt]
        linarith
      have htail_norm_sq : ‖AntipodalSphere.euclideanTail y.1‖ ^ 2 = 1 - (y.1 0) ^ 2 := by
        linarith
      have htail_norm : ‖AntipodalSphere.euclideanTail y.1‖ = Real.sqrt (1 - (y.1 0) ^ 2) := by
        rw [← htail_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      have htail_pos : 0 < ‖AntipodalSphere.euclideanTail y.1‖ := by
        rw [htail_norm]
        exact Real.sqrt_pos_of_pos h1_sub_pos
      let u : AntipodalSphere n :=
        ⟨‖AntipodalSphere.euclideanTail y.1‖⁻¹ • AntipodalSphere.euclideanTail y.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos htail_pos, inv_mul_cancel₀ (ne_of_gt htail_pos)]⟩
      let t : I := ⟨|y.1 0|, abs_nonneg (y.1 0), habs_lt.le⟩
      refine ⟨TopJoin.seg t u (realSignToZMod2 (y.1 0)), ?_⟩
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change |y.1 0| * zmod2Sign (realSignToZMod2 (y.1 0)) = y.1 0
        exact abs_mul_zmod2Sign_realSignToZMod2 (y.1 0)
      · change Real.sqrt (1 - |y.1 0| ^ 2) *
            (‖AntipodalSphere.euclideanTail y.1‖⁻¹ * AntipodalSphere.euclideanTail y.1 j) =
          y.1 j.succ
        rw [sq_abs, ← htail_norm, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt htail_pos), one_mul,
          AntipodalSphere.euclideanTail_apply]

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant join-suspension homeomorphism
$S^{n-1} * \mathbb{Z}/2\mathbb{Z} \cong_{\mathbb{Z}/2\mathbb{Z}} S^n$ upgraded from
`topJoinZMod2ToSphere n` via compactness of `TopJoin` and Hausdorffness of `AntipodalSphere`. -/
noncomputable def topJoinZMod2EquivariantHomeomorphSphere (n : ℕ) :
    EquivariantHomeomorph (Multiplicative (ZMod 2))
      (TopJoin (AntipodalSphere n) (Multiplicative (ZMod 2))) (AntipodalSphere (n + 1)) where
  toHomeomorph :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (topJoinZMod2ToSphere n)
      (bijective_topJoinZMod2ToSphere n)) (topJoinZMod2ToSphere n).continuous
  map_smul' := (topJoinZMod2ToSphere n).map_smul

/-- Forward evaluation of `topJoinZMod2EquivariantHomeomorphSphere n` agrees with
`topJoinZMod2ToSphere n`. -/
@[simp, grind =]
theorem topJoinZMod2EquivariantHomeomorphSphere_apply (n : ℕ)
    (z : TopJoin (AntipodalSphere n) (Multiplicative (ZMod 2))) :
    topJoinZMod2EquivariantHomeomorphSphere n z = topJoinZMod2ToSphere n z :=
  rfl

/-- View `topJoinZMod2EquivariantHomeomorphSphere n` as an `EquivariantMap`. -/
@[simp, grind =]
theorem topJoinZMod2EquivariantHomeomorphSphere_toEquivariantMap (n : ℕ) :
    (topJoinZMod2EquivariantHomeomorphSphere n).toEquivariantMap = topJoinZMod2ToSphere n := by
  ext z
  rfl

/-- Iterated $\mathbb{Z}/2\mathbb{Z}$-equivariant homeomorphism
$*^k(\mathbb{Z}/2\mathbb{Z}) \cong_{\mathbb{Z}/2\mathbb{Z}} S^k$ (`AntipodalSphere (k + 1)`),
defined recursively from `zmod2EquivariantHomeomorphSphereOne` at $k = 0$. -/
noncomputable def iteratedJoinZMod2EquivariantHomeomorphSphere :
    ∀ k : ℕ, EquivariantHomeomorph (Multiplicative (ZMod 2))
      (TopJoin.iteratedJoin k (Multiplicative (ZMod 2))) (AntipodalSphere (k + 1))
  | 0 => zmod2EquivariantHomeomorphSphereOne
  | k + 1 =>
    (TopJoin.equivariantHomeomorph (iteratedJoinZMod2EquivariantHomeomorphSphere k)
      (EquivariantHomeomorph.refl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))).trans
      (topJoinZMod2EquivariantHomeomorphSphere (k + 1))

/-- At $k = 0$, `iteratedJoinZMod2EquivariantHomeomorphSphere 0` is
`zmod2EquivariantHomeomorphSphereOne`. -/
@[simp, grind =]
theorem iteratedJoinZMod2EquivariantHomeomorphSphere_zero :
    iteratedJoinZMod2EquivariantHomeomorphSphere 0 = zmod2EquivariantHomeomorphSphereOne :=
  rfl

/-- Recursive step for `iteratedJoinZMod2EquivariantHomeomorphSphere (k + 1)`. -/
theorem iteratedJoinZMod2EquivariantHomeomorphSphere_succ (k : ℕ) :
    iteratedJoinZMod2EquivariantHomeomorphSphere (k + 1) =
      (TopJoin.equivariantHomeomorph (iteratedJoinZMod2EquivariantHomeomorphSphere k)
        (EquivariantHomeomorph.refl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))).trans
        (topJoinZMod2EquivariantHomeomorphSphere (k + 1)) :=
  rfl

/-- Inverse $\mathbb{Z}/2\mathbb{Z}$-equivariant homeomorphism
$S^k \cong_{\mathbb{Z}/2\mathbb{Z}} *^k(\mathbb{Z}/2\mathbb{Z})$ obtained by symmetrizing
`iteratedJoinZMod2EquivariantHomeomorphSphere k`. -/
noncomputable def sphereEquivariantHomeomorphIteratedJoinZMod2 (k : ℕ) :
    EquivariantHomeomorph (Multiplicative (ZMod 2))
      (AntipodalSphere (k + 1)) (TopJoin.iteratedJoin k (Multiplicative (ZMod 2))) :=
  (iteratedJoinZMod2EquivariantHomeomorphSphere k).symm

theorem sphereEquivariantHomeomorphIteratedJoinZMod2_def (k : ℕ) :
    sphereEquivariantHomeomorphIteratedJoinZMod2 k =
      (iteratedJoinZMod2EquivariantHomeomorphSphere k).symm :=
  rfl

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant map
$S^k \to_{\mathbb{Z}/2\mathbb{Z}} *^k(\mathbb{Z}/2\mathbb{Z})$ underlying
`sphereEquivariantHomeomorphIteratedJoinZMod2 k`. -/
noncomputable def sphereToIteratedJoin (k : ℕ) :
    EquivariantMap (Multiplicative (ZMod 2))
      (AntipodalSphere (k + 1)) (TopJoin.iteratedJoin k (Multiplicative (ZMod 2))) :=
  (sphereEquivariantHomeomorphIteratedJoinZMod2 k).toEquivariantMap

theorem sphereToIteratedJoin_def (k : ℕ) :
    sphereToIteratedJoin k =
      (sphereEquivariantHomeomorphIteratedJoinZMod2 k).toEquivariantMap :=
  rfl

/-- Evaluating `sphereToIteratedJoin k` agrees with
`sphereEquivariantHomeomorphIteratedJoinZMod2 k`. -/
@[simp, grind =]
theorem sphereToIteratedJoin_apply (k : ℕ) (x : AntipodalSphere (k + 1)) :
    sphereToIteratedJoin k x = sphereEquivariantHomeomorphIteratedJoinZMod2 k x :=
  rfl

/-- Iterated right-join $\mathbb{Z}/2\mathbb{Z}$-equivariant homeomorphism
$S^{m-1} *_q \mathbb{Z}/2\mathbb{Z} \cong_{\mathbb{Z}/2\mathbb{Z}} S^{m+q-1}$ for all
$m, q \in \mathbb{N}$. -/
noncomputable def iteratedJoinWithZMod2SphereHomeomorph (m : ℕ) :
    ∀ q : ℕ, EquivariantHomeomorph (Multiplicative (ZMod 2))
      (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) (AntipodalSphere m))
      (AntipodalSphere (m + q))
  | 0 => EquivariantHomeomorph.refl (Multiplicative (ZMod 2)) (AntipodalSphere m)
  | q + 1 =>
    (TopJoin.equivariantHomeomorph (iteratedJoinWithZMod2SphereHomeomorph m q)
      (EquivariantHomeomorph.refl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))).trans
      (topJoinZMod2EquivariantHomeomorphSphere (m + q))

/-- At $q = 0$, `iteratedJoinWithZMod2SphereHomeomorph m 0` is the identity equivariant
homeomorphism on `AntipodalSphere m`. -/
@[simp, grind =]
theorem iteratedJoinWithZMod2SphereHomeomorph_zero (m : ℕ) :
    iteratedJoinWithZMod2SphereHomeomorph m 0 =
      EquivariantHomeomorph.refl (Multiplicative (ZMod 2)) (AntipodalSphere m) :=
  rfl

/-- Recursive step for `iteratedJoinWithZMod2SphereHomeomorph m (q + 1)`. -/
theorem iteratedJoinWithZMod2SphereHomeomorph_succ (m q : ℕ) :
    iteratedJoinWithZMod2SphereHomeomorph m (q + 1) =
      (TopJoin.equivariantHomeomorph (iteratedJoinWithZMod2SphereHomeomorph m q)
        (EquivariantHomeomorph.refl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))).trans
        (topJoinZMod2EquivariantHomeomorphSphere (m + q)) :=
  rfl

end SphereJoinHomeomorph

/-! ### Subgroup-restriction and level/stable-level bridges over `Multiplicative (ZMod 2)` -/

section LevelBridges

/-- Compatibility between `TopJoin.instMulActionIteratedJoinWith.toSMul` and
`TopJoin.instSMulIteratedJoinWith`. -/
theorem TopJoin.instMulActionIteratedJoinWith_toSMul_eq {G : Type*} [Monoid G] (q : ℕ)
    (A X : Type u) [instA : MulAction G A] [instX : MulAction G X] :
    (TopJoin.instMulActionIteratedJoinWith q A X).toSMul =
      @TopJoin.instSMulIteratedJoinWith G q A X instA.toSMul instX.toSMul := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg (fun s ↦ @TopJoin.instSMul _ A G s instA.toSMul) ih

/-- Over `Multiplicative (ZMod 2)`, subgroup-restriction constant-hit into
`TopJoin.iteratedJoin k (Multiplicative (ZMod 2))` is equivalent to subgroup-restriction
constant-hit into `AntipodalSphere (k + 1)`. -/
theorem restrictionHitsConstant_iteratedJoin_zmod2_iff_sphere_right
    (H : Subgroup (Multiplicative (ZMod 2))) (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (k : ℕ) :
    RestrictionHitsConstant (Multiplicative (ZMod 2)) H X
      (TopJoin.iteratedJoin k (Multiplicative (ZMod 2))) ↔
      RestrictionHitsConstant (Multiplicative (ZMod 2)) H X (AntipodalSphere (k + 1)) := by
  have he : @EquivariantHomeomorph (Multiplicative (ZMod 2))
      (TopJoin.iteratedJoin k (Multiplicative (ZMod 2))) (AntipodalSphere (k + 1)) _ _
      (TopJoin.instMulActionIteratedJoinWith k (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2))).toSMul AntipodalSphere.instMulAction.toSMul := by
    rw [TopJoin.instMulActionIteratedJoinWith_toSMul_eq]
    exact iteratedJoinZMod2EquivariantHomeomorphSphere k
  exact RestrictionHitsConstant.iff_of_equivariantHomeomorph_right he

/-- All-dimension Borsuk–Ulam non-existence in join form: there is no continuous
$\mathbb{Z}/2\mathbb{Z}$-equivariant map $*^{q+1}(\mathbb{Z}/2\mathbb{Z}) \to
*^q(\mathbb{Z}/2\mathbb{Z})$. -/
theorem isEmpty_equivariantMap_iteratedJoin_zmod2_succ (q : ℕ) :
    IsEmpty (EquivariantMap (Multiplicative (ZMod 2))
      (TopJoin.iteratedJoin (q + 1) (Multiplicative (ZMod 2)))
      (TopJoin.iteratedJoin q (Multiplicative (ZMod 2)))) :=
  ⟨fun f ↦ (borsukUlamFor (q + 1)).false
    (((iteratedJoinZMod2EquivariantHomeomorphSphere q).toEquivariantMap.comp f).comp
      (sphereToIteratedJoin (q + 1)))⟩

/-- All-dimension Borsuk–Ulam non-existence on equivariant homotopy classes:
$[*^{q+1}(\mathbb{Z}/2\mathbb{Z}), *^q(\mathbb{Z}/2\mathbb{Z})]^{\mathbb{Z}/2\mathbb{Z}}$ is empty
for every $q \in \mathbb{N}$. -/
theorem isEmpty_equivariantHomotopyClasses_iteratedJoin_zmod2_succ (q : ℕ) :
    IsEmpty (EquivariantHomotopyClasses (Multiplicative (ZMod 2))
      (TopJoin.iteratedJoin (q + 1) (Multiplicative (ZMod 2)))
      (TopJoin.iteratedJoin q (Multiplicative (ZMod 2)))) :=
  ⟨fun c ↦ by
    obtain ⟨f, _⟩ := Quotient.exists_rep c
    exact (isEmpty_equivariantMap_iteratedJoin_zmod2_succ q).false f⟩

namespace EquivariantHomotopyClasses

/-- `IsEmpty` instance on
`EquivariantHomotopyClasses (Multiplicative (ZMod 2)) (*^(q+1) (ℤ/2)) (*^q (ℤ/2))`. -/
instance instIsEmptyIteratedJoinZMod2Succ (q : ℕ) :
    IsEmpty (EquivariantHomotopyClasses (Multiplicative (ZMod 2))
      (TopJoin.iteratedJoin (q + 1) (Multiplicative (ZMod 2)))
      (TopJoin.iteratedJoin q (Multiplicative (ZMod 2)))) :=
  isEmpty_equivariantHomotopyClasses_iteratedJoin_zmod2_succ q

end EquivariantHomotopyClasses

/-- On any nonempty $\mathbb{Z}/2\mathbb{Z}$-space `X` satisfying `GJoinDestabilizes` against all
iterated self-joins $*^k(\mathbb{Z}/2\mathbb{Z})$, the stable and unstable
$\mathbb{Z}/2\mathbb{Z}$-levels coincide. -/
theorem slevelA_zmod2_eq_levelA_of_gJoinDestabilizes {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] [Nonempty X]
    (hdestab : ∀ k : ℕ, GJoinDestabilizes (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X
      (TopJoin.iteratedJoin k (Multiplicative (ZMod 2)))) :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X =
      levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X :=
  slevelA_eq_levelA_of_gJoinDestabilizes
    (isEmpty_iteratedJoinWith_succ_of_nonempty
      isEmpty_equivariantHomotopyClasses_iteratedJoin_zmod2_succ)
    hdestab

/-- For every nonempty $\mathbb{Z}/2\mathbb{Z}$-space `X`, the Dai–Lam–Milgram unstable level
`levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X` coincides with the Dai–Lam classical
sphere level `classicalLevel X`. -/
theorem levelA_zmod2_eq_classicalLevel (X : Type) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] [Nonempty X] :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X = classicalLevel X := by
  have hno_neg := isEmpty_iteratedJoinWith_succ_of_nonempty (X := X)
    isEmpty_equivariantHomotopyClasses_iteratedJoin_zmod2_succ
  refine le_antisymm ?_ ?_
  · rw [classicalLevel_def]
    refine le_sInf ?_
    rintro _ ⟨n, hn, rfl, hc⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hjoin : Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X
        (TopJoin.iteratedJoin k (Multiplicative (ZMod 2)))) :=
      (EquivariantHomotopyClasses.equivOfHomeomorphRight
        (iteratedJoinZMod2EquivariantHomeomorphSphere k)).nonempty_congr.mpr hc
    exact (levelA_le_succ_natCast_iff k).mpr hjoin
  · by_cases htop : levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X = ⊤
    · rw [htop]
      exact le_top
    · have hlink_top :
          link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X
            (Multiplicative (ZMod 2)) ≠ ⊤ := by
        intro hl
        apply htop
        rw [levelA_def, hl, EReal.top_add_of_ne_bot (by decide)]
      let S := links (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X
        (Multiplicative (ZMod 2))
      have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
        hlink_top (by rw [link_def, show links _ _ _ _ = ∅ from hemp, sInf_empty])
      have hex : ∃ k : ℕ, Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X
          (TopJoin.iteratedJoin k (Multiplicative (ZMod 2)))) := by
        obtain ⟨z, hz⟩ := hS_ne
        rcases hz with ⟨k, rfl, hk⟩ | ⟨n, rfl, hn⟩
        · exact ⟨k, hk⟩
        · rcases n with _ | m
          · exact ⟨0, hn⟩
          · obtain ⟨c⟩ := (link_le_neg_natCast_iff 1).mp
              ((sInf_le (Or.inr ⟨m + 1, rfl, hn⟩)).trans
                (EReal.neg_le_neg_iff.mpr (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))))
            exact False.elim ((hno_neg 0).false c)
      classical
      let k₀ := Nat.find hex
      have hk₀ : Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X
          (TopJoin.iteratedJoin k₀ (Multiplicative (ZMod 2)))) := Nat.find_spec hex
      have hlink_eq : link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) X
          (Multiplicative (ZMod 2)) = (k₀ : EReal) := by
        refine le_antisymm ((link_le_natCast_iff k₀).mpr hk₀) (le_sInf fun w hw ↦ ?_)
        rcases hw with ⟨j, rfl, hj⟩ | ⟨r, rfl, hr⟩
        · exact Nat.cast_le.mpr (Nat.find_min' hex hj)
        · rcases r with _ | m
          · have hr0 : Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X
                (TopJoin.iteratedJoin 0 (Multiplicative (ZMod 2)))) := hr
            have hk₀0 : k₀ ≤ 0 := Nat.find_min' hex hr0
            simp [Nat.le_zero.mp hk₀0]
          · obtain ⟨c⟩ := (link_le_neg_natCast_iff 1).mp
              ((sInf_le (Or.inr ⟨m + 1, rfl, hr⟩)).trans
                (EReal.neg_le_neg_iff.mpr (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))))
            exact False.elim ((hno_neg 0).false c)
      have hsp : Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X
          (AntipodalSphere (k₀ + 1))) :=
        (EquivariantHomotopyClasses.equivOfHomeomorphRight
          (iteratedJoinZMod2EquivariantHomeomorphSphere k₀)).nonempty_congr.mp hk₀
      obtain ⟨c⟩ := hsp
      obtain ⟨f, _⟩ := Quotient.exists_rep c
      have hcast : (k₀ : EReal) + 1 = ((k₀ + 1 : ℕ) : EReal) := by exact_mod_cast rfl
      rw [levelA_def, hlink_eq, hcast]
      exact (classicalLevel_le_natCast_iff X (Nat.succ_pos k₀)).mpr ⟨f⟩

end LevelBridges

/-! ### All-dimension sphere and projective stable level evaluations -/

section Evaluations

/-- Unconditional Dai–Lam–Milgram unstable $\mathbb{Z}/2\mathbb{Z}$-level of the $m$-sphere
$S^m = \mathrm{AntipodalSphere}\ (m + 1)$ in every dimension:
`levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) = m + 1`. -/
@[simp]
theorem levelA_zmod2_antipodalSphere (m : ℕ) :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) =
      ((m + 1 : ℕ) : EReal) := by
  rw [levelA_zmod2_eq_classicalLevel, classicalLevel_antipodalSphere]

/-- Exact unstable $\mathbb{Z}/2\mathbb{Z}$-level of the $0$-sphere $S^0 =
\mathrm{AntipodalSphere}\ 1$:
`levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 1) = 1`. -/
theorem levelA_zmod2_antipodalSphere_one :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 1) = 1 := by
  rw [levelA_zmod2_antipodalSphere 0]
  simp

/-- Unconditional Dai–Lam–Milgram stable $\mathbb{Z}/2\mathbb{Z}$-level of the $m$-sphere
$S^m = \mathrm{AntipodalSphere}\ (m + 1)$ in every dimension:
`slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) = m + 1`. -/
@[simp]
theorem slevelA_zmod2_antipodalSphere (m : ℕ) :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) =
      ((m + 1 : ℕ) : EReal) := by
  refine le_antisymm
    ((slevelA_le_levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (AntipodalSphere (m + 1))).trans_eq (levelA_zmod2_antipodalSphere m)) ?_
  rcases m with _ | k
  · rw [slevelA_def, slink_def]
    have h0 : (0 : EReal) ≤
        ⨅ q : ℕ, link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
          (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) (AntipodalSphere 1))
          (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
      refine le_iInf fun q ↦ le_sInf fun z hz ↦ ?_
      rcases hz with ⟨j, rfl, _⟩ | ⟨r, rfl, hr⟩
      · exact_mod_cast Nat.zero_le j
      · rcases r with _ | s
        · simp
        · have hneg1 : link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
              (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) (AntipodalSphere 1))
              (TopJoin.iteratedJoinWith q (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ≤
                -((1 : ℕ) : EReal) :=
            (sInf_le (Or.inr ⟨s + 1, rfl, hr⟩)).trans
              (EReal.neg_le_neg_iff.mpr (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le s))))
          have h1 := (link_le_neg_natCast_iff 1).mp hneg1
          have hadd := (TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_left
            1 q).mp h1
          obtain ⟨c⟩ := hadd
          obtain ⟨f, _⟩ := Quotient.exists_rep c
          have hf_sp : EquivariantMap (Multiplicative (ZMod 2))
              (AntipodalSphere (1 + (q + 1))) (AntipodalSphere (q + 1)) :=
            ((iteratedJoinZMod2EquivariantHomeomorphSphere q).toEquivariantMap.comp f).comp
              (iteratedJoinWithZMod2SphereHomeomorph 1 (q + 1)).symm.toEquivariantMap
          have hbu_eq : 1 + (q + 1) = (q + 1) + 1 := Nat.add_comm 1 (q + 1)
          exact False.elim ((borsukUlamFor (q + 1)).false (hbu_eq ▸ hf_sp))
    simpa using add_le_add_left h0 1
  · by_contra hlt
    have hle_k : slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
        (AntipodalSphere (k + 1 + 1)) ≤ ((k + 1 : ℕ) : EReal) := by
      rw [slevelA_def] at hlt ⊢
      have hcast1 : ((k + 1 + 1 : ℕ) : EReal) = ((k + 1 : ℕ) : EReal) + 1 := by
        exact_mod_cast rfl
      have hcast0 : ((k + 1 : ℕ) : EReal) = (k : EReal) + 1 := by
        exact_mod_cast rfl
      rw [hcast1, ereal_add_one_le_add_one_iff] at hlt
      obtain ⟨q, hq⟩ := iInf_lt_iff.mp (not_le.mp hlt)
      obtain ⟨z, hz, hzlt⟩ := sInf_lt_iff.mp hq
      have hz_le : z ≤ (k : EReal) := by
        rcases hz with ⟨j, rfl, _⟩ | ⟨r, rfl, _⟩
        · exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hzlt))
        · have hneg0 : -((r : ℕ) : EReal) ≤ 0 := by simp
          exact hneg0.trans (by exact_mod_cast Nat.zero_le k)
      rw [hcast0, ereal_add_one_le_add_one_iff]
      exact (iInf_le _ q).trans ((sInf_le hz).trans hz_le)
    obtain ⟨q, hq⟩ := (slevelA_le_succ_natCast_iff k).mp hle_k
    obtain ⟨c⟩ := hq
    obtain ⟨f, _⟩ := Quotient.exists_rep c
    have hf_sp : EquivariantMap (Multiplicative (ZMod 2))
        (AntipodalSphere (k + 1 + 1 + q)) (AntipodalSphere (k + q + 1)) :=
      ((iteratedJoinZMod2EquivariantHomeomorphSphere (k + q)).toEquivariantMap.comp f).comp
        (iteratedJoinWithZMod2SphereHomeomorph (k + 1 + 1) q).symm.toEquivariantMap
    have hbu_eq : k + 1 + 1 + q = (k + q + 1) + 1 := by omega
    exact (borsukUlamFor (k + q + 1)).false (hbu_eq ▸ hf_sp)

/-- Exact stable $\mathbb{Z}/2\mathbb{Z}$-level of the $0$-sphere $S^0 =
\mathrm{AntipodalSphere}\ 1$:
`slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 1) = 1`. -/
theorem slevelA_zmod2_antipodalSphere_one :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 1) = 1 := by
  rw [slevelA_zmod2_antipodalSphere 0]
  simp

/-- Exact stable $\mathbb{Z}/2\mathbb{Z}$-level of `Multiplicative (ZMod 2)` acting on itself:
`slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) = 1`. -/
@[simp]
theorem slevelA_zmod2_self :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) = 1 := by
  refine le_antisymm
    ((slevelA_le_of_equivariantMap zmod2EquivariantHomeomorphSphereOne.toEquivariantMap).trans_eq
      slevelA_zmod2_antipodalSphere_one)
    (slevelA_zmod2_antipodalSphere_one.symm.trans_le
      (slevelA_le_of_equivariantMap zmod2EquivariantHomeomorphSphereOne.symm.toEquivariantMap))

/-- Exact stable $\mathbb{Z}/2\mathbb{Z}$-level of the self-join
$(\mathbb{Z}/2\mathbb{Z}) * (\mathbb{Z}/2\mathbb{Z})$:
`slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  (TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) = 2`. -/
@[simp]
theorem slevelA_topJoin_zmod2_self :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) = 2 := by
  have he := iteratedJoinZMod2EquivariantHomeomorphSphere 1
  have h1 := slevelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) he.toEquivariantMap
  have h2 := slevelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) he.symm.toEquivariantMap
  have hsp : slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 2) = 2 :=
    by simp
  exact le_antisymm (h1.trans_eq hsp) (hsp.symm.trans_le h2)

/-- Exact unstable $\mathbb{Z}/2\mathbb{Z}$-level of quaternionic-involutive $\mathbb{CP}^1$
(`ComplexProjectiveQuat 1`):
`levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) = 3`. -/
@[simp]
theorem levelA_zmod2_complexProjectiveQuat_one :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) = 3 := by
  have h1 := levelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) hopfEquivariantMap
  have h2 := levelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) hopfInverseEquivariantMap
  have hsp : levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 3) = 3 :=
    by simp
  exact le_antisymm (h1.trans_eq hsp) (hsp.symm.trans_le h2)

/-- Exact stable $\mathbb{Z}/2\mathbb{Z}$-level of quaternionic-involutive $\mathbb{CP}^1$
(`ComplexProjectiveQuat 1`):
`slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) = 3`. -/
@[simp]
theorem slevelA_zmod2_complexProjectiveQuat_one :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) = 3 := by
  have h1 := slevelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) hopfEquivariantMap
  have h2 := slevelA_le_of_equivariantMap (A := Multiplicative (ZMod 2)) hopfInverseEquivariantMap
  have hsp : slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (AntipodalSphere 3) = 3 :=
    by simp
  exact le_antisymm (h1.trans_eq hsp) (hsp.symm.trans_le h2)

/-- General Hopf upper bound on the unstable $\mathbb{Z}/2\mathbb{Z}$-level of
`ComplexProjectiveQuat (k + 1)`:
$\mathrm{level}_{\mathbb{Z}/2}(\mathbb{CP}^{2k+1}) \le 3(k + 1)$. -/
theorem levelA_zmod2_complexProjectiveQuat_le (k : ℕ) :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat (k + 1)) ≤
      ((3 * (k + 1) : ℕ) : EReal) := by
  have hle := levelA_le_of_equivariantMap (A := Multiplicative (ZMod 2))
    (complexProjectiveQuatToSphere (k + 1))
  have hsp : levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (AntipodalSphere (3 * (k + 1))) = ((3 * (k + 1) : ℕ) : EReal) := by
    have heq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [heq, levelA_zmod2_antipodalSphere]
  exact hle.trans_eq hsp

/-- General Hopf upper bound on the stable $\mathbb{Z}/2\mathbb{Z}$-level of
`ComplexProjectiveQuat (k + 1)`:
$\mathrm{slevel}_{\mathbb{Z}/2}(\mathbb{CP}^{2k+1}) \le 3(k + 1)$. -/
theorem slevelA_zmod2_complexProjectiveQuat_le (k : ℕ) :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat (k + 1)) ≤
      ((3 * (k + 1) : ℕ) : EReal) :=
  (slevelA_le_levelA _ _ _).trans (levelA_zmod2_complexProjectiveQuat_le k)

/-- Projective pushforward inequality on unstable $\mathbb{Z}/2\mathbb{Z}$-levels along
`realToComplexProjectiveQuatMap k`:
$\mathrm{level}_{\mathbb{Z}/2}(\mathbb{RP}^{4k-1}) \le
\mathrm{level}_{\mathbb{Z}/2}(\mathbb{CP}^{2k-1})$. -/
theorem levelA_zmod2_realProjectiveOdd_two_mul_le (k : ℕ) :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd (2 * k)) ≤
      levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) :=
  levelA_le_of_equivariantMap (realToComplexProjectiveQuatMap k)

/-- Projective pushforward inequality on stable $\mathbb{Z}/2\mathbb{Z}$-levels along
`realToComplexProjectiveQuatMap k`:
$\mathrm{slevel}_{\mathbb{Z}/2}(\mathbb{RP}^{4k-1}) \le
\mathrm{slevel}_{\mathbb{Z}/2}(\mathbb{CP}^{2k-1})$. -/
theorem slevelA_zmod2_realProjectiveOdd_two_mul_le (k : ℕ) :
    slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (RealProjectiveOdd (2 * k)) ≤
      slevelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) :=
  slevelA_le_of_equivariantMap (realToComplexProjectiveQuatMap k)

end Evaluations
