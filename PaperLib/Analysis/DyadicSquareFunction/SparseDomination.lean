module

public import PaperLib.Analysis.DyadicSquareFunction.Orthogonality

/-!
# Pointwise Sparse Domination of the Dyadic Square Function on a Cube

This module proves the stopping-cube pointwise sparse domination theorem for finite-horizon
dyadic martingale square functions on a top dyadic cube $Q_{\mathrm{top}} = Q(K, M) \subset
\mathbb{R}^d$ ($d \ne 0$) under standard Lean axioms.

Given a truncation depth $N \in \mathbb{N}$ and a function $g : \mathbb{R}^d \to \mathbb{R}$
integrable on $Q_{\mathrm{top}}$, we construct by top-down stopping induction a finite collection
$\mathcal{S}$ of dyadic subcubes of $Q_{\mathrm{top}}$ together with pairwise disjoint measurable
major subsets $E(s) \subseteq Q(s)$ satisfying $|Q(s)| \le 2 |E(s)|$ and
$$\sum_{q \in F} (\Delta_{Q(q)} g(x))^2
  \le 128 \cdot 4^d \sum_{s \in \mathcal{S}}
    \left(\fint_{Q(s)} |g(y)| \, dy\right)^2 \mathbf{1}_{Q(s)}(x)$$
pointwise for all $x \in \mathbb{R}^d$ and every finite family $F$ of dyadic subcubes of
$Q_{\mathrm{top}}$ of level $\ge K - N$.

## Main declarations

* `MeasureTheory.exists_sparse_domination_dyadicSquareFunction_cube`: stopping-cube pointwise
  sparse domination of finite-horizon dyadic square functions on a top dyadic cube.
* `MeasureTheory.sum_sq_dyadicDiff_zero`: base-case witness verifying vanishing of finite
  martingale-difference square sums on the zero function.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

section SparseDominationCube

variable {d : ℕ}

/-- Base-case witness: every finite square sum of dyadic martingale differences of the zero
function vanishes identically. -/
@[simp]
theorem sum_sq_dyadicDiff_zero (F : Finset (ℤ × (Fin d → ℤ))) (x : Fin d → ℝ) :
    (∑ q ∈ F, (dyadicDiff q.1 q.2 (fun _ ↦ (0 : ℝ)) x) ^ 2) = 0 := by
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  simp [dyadicDiff_def]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ hf _)
    exact hunion.trans (add_le_add le_rfl ih)

private lemma exists_maximal_cube_in_finset [NeZero d] {U : Finset (ℤ × (Fin d → ℤ))}
    {q : ℤ × (Fin d → ℤ)} (hq : q ∈ U) :
    ∃ r ∈ U, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2 ∧
      ∀ r' ∈ U, TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r := by
  classical
  let S := U.filter fun r ↦ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2
  have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, Subset.rfl⟩⟩
  obtain ⟨r, hrS, hmax⟩ := S.exists_maximalFor Prod.fst hSne
  obtain ⟨hrU, hqr⟩ := Finset.mem_filter.mp hrS
  refine ⟨r, hrU, hqr, fun r' hr'U hrr' ↦ ?_⟩
  have hr'S : r' ∈ S := Finset.mem_filter.mpr ⟨hr'U, hqr.trans hrr'⟩
  have hle1 : r.1 ≤ r'.1 := by
    have hvol := measure_mono (μ := volume) hrr'
    rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin] at hvol
    by_contra hlt
    exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol)
      (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two (by omega)) (by positivity) (NeZero.ne d))
  have hle2 : r'.1 ≤ r.1 := hmax hr'S hle1
  have hk : r.1 = r'.1 := le_antisymm hle1 hle2
  obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty r.1 r.2
  have hx' : x ∈ TauCeti.dyadicCube r.1 r'.2 := hk ▸ hrr' hx
  have hm : r.2 = r'.2 := by
    by_contra hne
    exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx hx'
  exact Prod.ext hk.symm hm.symm

private def levelPositions (K : ℤ) (M : Fin d → ℤ) : ℕ → Finset (Fin d → ℤ)
  | 0 => {M}
  | n + 1 =>
      (levelPositions K M n).biUnion fun m ↦
        Finset.univ.image fun ε : Fin d → Bool ↦ fun i ↦ 2 * m i + if ε i then 1 else 0

private lemma mem_levelPositions_iff (K : ℤ) (M : Fin d → ℤ) :
    ∀ (n : ℕ) {m : Fin d → ℤ},
      m ∈ levelPositions K M n ↔
        TauCeti.dyadicCube (K - (n : ℤ)) m ⊆ TauCeti.dyadicCube K M
  | 0, m => by
      simp only [levelPositions, Finset.mem_singleton, Nat.cast_zero, sub_zero]
      refine ⟨fun h ↦ h ▸ Subset.rfl, fun h ↦ ?_⟩
      by_contra hne
      obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty K m
      exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx (h hx)
  | n + 1, m => by
      simp only [levelPositions, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      have hk : K - ((n + 1 : ℕ) : ℤ) = (K - (n : ℤ)) - 1 := by push_cast; ring
      rw [hk]
      constructor
      · rintro ⟨m', hm', ε, rfl⟩
        have hchild : TauCeti.dyadicCube ((K - (n : ℤ)) - 1)
            (fun i ↦ 2 * m' i + if ε i then 1 else 0) ⊆ TauCeti.dyadicCube (K - (n : ℤ)) m' := by
          rw [← dyadicChildCube_def]
          exact iUnion_dyadicChildCube (K - (n : ℤ)) m' ▸ Set.subset_iUnion _ ε
        exact hchild.trans ((mem_levelPositions_iff K M n).mp hm')
      · intro hsub
        obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty ((K - (n : ℤ)) - 1) m
        set m' := TauCeti.dyadicIndex (K - (n : ℤ)) x
        have hsub' : TauCeti.dyadicCube ((K - (n : ℤ)) - 1) m ⊆
            TauCeti.dyadicCube (K - (n : ℤ)) m' :=
          TauCeti.dyadicCube_subset_dyadicCube (by omega) hx
        have hm'sub : TauCeti.dyadicCube (K - (n : ℤ)) m' ⊆ TauCeti.dyadicCube K M :=
          (TauCeti.dyadicCube_subset_or_disjoint (by omega) m' M).resolve_right fun hd ↦
            Set.disjoint_left.mp hd (TauCeti.mem_dyadicCube_dyadicIndex _ x) (hsub hx)
        obtain ⟨ε, hxε⟩ := Set.mem_iUnion.mp
          (iUnion_dyadicChildCube (K - (n : ℤ)) m' ▸ hsub' hx)
        have hm_eq : (fun i ↦ 2 * m' i + if ε i then 1 else 0) = m := by
          by_contra hne
          rw [dyadicChildCube_def] at hxε
          exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hxε hx
        exact ⟨m', (mem_levelPositions_iff K M n).mpr hm'sub, ε, hm_eq⟩

private def treeCubes (K : ℤ) (M : Fin d → ℤ) (L : ℕ) : Finset (ℤ × (Fin d → ℤ)) :=
  (Finset.range (L + 1)).biUnion fun j ↦
    (levelPositions K M j).image fun m ↦ (K - (j : ℤ), m)

private lemma dyadicCube_le_of_subset' [NeZero d] {j k : ℤ} {m₁ m₂ : Fin d → ℤ}
    (hsub : TauCeti.dyadicCube j m₁ ⊆ TauCeti.dyadicCube k m₂) : j ≤ k := by
  have hvol := measure_mono (μ := volume) hsub
  rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin] at hvol
  by_contra hlt
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol)
    (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two (by omega)) (by positivity) (NeZero.ne d))

private lemma dyadicCube_ssubset_iff_lt' [NeZero d] {j k : ℤ} {m₁ m₂ : Fin d → ℤ}
    (hsub : TauCeti.dyadicCube j m₁ ⊆ TauCeti.dyadicCube k m₂) :
    (TauCeti.dyadicCube j m₁ ⊂ TauCeti.dyadicCube k m₂) ↔ j < k := by
  refine ⟨fun hss ↦ lt_of_le_of_ne (dyadicCube_le_of_subset' hsub) fun hjk ↦ hss.2 ?_,
    fun hlt ↦ ⟨hsub, fun hrev ↦ ?_⟩⟩
  · subst hjk
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty j m₁
    have hm : m₁ = m₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx (hsub hx)
    rw [hm]
  · have := (dyadicCube_inj (Subset.antisymm hsub hrev)).1; omega

private lemma mem_treeCubes_iff [NeZero d] (K : ℤ) (M : Fin d → ℤ) (L : ℕ)
    {q : ℤ × (Fin d → ℤ)} :
    q ∈ treeCubes K M L ↔
      K - (L : ℤ) ≤ q.1 ∧ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube K M := by
  simp only [treeCubes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, m, hm, rfl⟩
    exact ⟨by omega, (mem_levelPositions_iff K M j).mp hm⟩
  · rintro ⟨hlo, hsub⟩
    have hhi : q.1 ≤ K := dyadicCube_le_of_subset' hsub
    let j : ℕ := (K - q.1).toNat
    have hj_eq : K - (j : ℤ) = q.1 := by omega
    refine ⟨j, by omega, q.2, (mem_levelPositions_iff K M j).mpr (hj_eq.symm ▸ hsub),
      Prod.ext hj_eq rfl⟩

private noncomputable def cubeCentre (q : ℤ × (Fin d → ℤ)) : Fin d → ℝ :=
  fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1

private lemma cubeCentre_mem (q : ℤ × (Fin d → ℤ)) :
    cubeCentre q ∈ TauCeti.dyadicCube q.1 q.2 :=
  TauCeti.centre_mem_dyadicCube q.1 q.2

private lemma dyadicDiff_eq_on_ssubset [NeZero d] {r q : ℤ × (Fin d → ℤ)}
    (hss : TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube q.1 q.2)
    (g : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : x ∈ TauCeti.dyadicCube r.1 r.2) :
    dyadicDiff q.1 q.2 g x = dyadicDiff q.1 q.2 g (cubeCentre r) := by
  have hlt : r.1 < q.1 := (dyadicCube_ssubset_iff_lt' hss.1).mp hss
  have hc : cubeCentre r ∈ TauCeti.dyadicCube q.1 q.2 := hss.1 (cubeCentre_mem r)
  obtain ⟨ε, hcε⟩ := Set.mem_iUnion.mp (iUnion_dyadicChildCube q.1 q.2 ▸ hc)
  have hsubε : TauCeti.dyadicCube r.1 r.2 ⊆ dyadicChildCube q.1 q.2 ε := by
    rw [dyadicChildCube_def]
    exact (TauCeti.dyadicCube_subset_or_disjoint (by omega) r.2 _).resolve_right fun hd ↦
      Set.disjoint_left.mp hd (cubeCentre_mem r) hcε
  rw [dyadicDiff_of_mem_child (hsubε hx), dyadicDiff_of_mem_child hcε]

private noncomputable def absAvg (g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  ⨍ y in TauCeti.dyadicCube s.1 s.2, |g y| ∂volume

private lemma absAvg_nonneg (g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    0 ≤ absAvg g s := by
  rw [absAvg, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg (TauCeti.measurableSet_dyadicCube s.1 s.2) fun _ _ ↦ abs_nonneg _)

private lemma volume_real_dyadicCube (k : ℤ) (m : Fin d → ℤ) :
    volume.real (TauCeti.dyadicCube k m) = ((2 : ℝ) ^ k) ^ d := by
  rw [measureReal_def, TauCeti.volume_dyadicCube, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

private lemma volume_real_dyadicCube_pos (k : ℤ) (m : Fin d → ℤ) :
    0 < volume.real (TauCeti.dyadicCube k m) := by
  rw [volume_real_dyadicCube]; positivity

private lemma mul_absAvg_eq_setIntegral (g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    volume.real (TauCeti.dyadicCube s.1 s.2) * absAvg g s =
      ∫ y in TauCeti.dyadicCube s.1 s.2, |g y| ∂volume := by
  rw [absAvg, setAverage_eq, smul_eq_mul,
    mul_inv_cancel_left₀ (volume_real_dyadicCube_pos s.1 s.2).ne']

private lemma abs_setAverage_le_absAvg {g : (Fin d → ℝ) → ℝ} {s : ℤ × (Fin d → ℤ)} :
    |⨍ y in TauCeti.dyadicCube s.1 s.2, g y ∂volume| ≤ absAvg g s := by
  rw [absAvg, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (volume_real_dyadicCube_pos s.1 s.2))]
  gcongr
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (f := g) (μ := volume.restrict (TauCeti.dyadicCube s.1 s.2))

private noncomputable def strictSquareSum (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) (s r : ℤ × (Fin d → ℤ)) : ℝ :=
  ∑ q ∈ treeCubes K M N,
    @ite ℝ (TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube q.1 q.2 ∧
        TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2)
      (Classical.propDecidable _)
      ((dyadicDiff q.1 q.2 g (cubeCentre r)) ^ 2) 0

private lemma strictSquareSum_eq_filter (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) (s r : ℤ × (Fin d → ℤ))
    [DecidablePred fun q : ℤ × (Fin d → ℤ) ↦
      TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube q.1 q.2 ∧
        TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2] :
    strictSquareSum K M N g s r =
      ∑ q ∈ (treeCubes K M N).filter (fun q ↦
          TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube q.1 q.2 ∧
            TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2),
        (dyadicDiff q.1 q.2 g (cubeCentre r)) ^ 2 := by
  unfold strictSquareSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h : TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube q.1 q.2 ∧
      TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2 <;> simp [h]

private lemma strictSquareSum_self (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    strictSquareSum K M N g s s = 0 := by
  classical
  rw [strictSquareSum_eq_filter]
  exact Finset.sum_eq_zero fun q hq ↦
    (lt_irrefl _ ((Finset.mem_filter.mp hq).2.1.trans_le (Finset.mem_filter.mp hq).2.2)).elim

private def isBadSubcube (K : ℤ) (M : Fin d → ℤ) (N : ℕ) (g : (Fin d → ℝ) → ℝ)
    (s r : ℤ × (Fin d → ℤ)) : Prop :=
  r ∈ treeCubes K M (N + 1) ∧
    TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube s.1 s.2 ∧
    (4 * absAvg g s < absAvg g r ∨
      (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 < strictSquareSum K M N g s r)

private noncomputable def stoppingChildren (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : Finset (ℤ × (Fin d → ℤ)) :=
  @Finset.filter (ℤ × (Fin d → ℤ))
    (fun r ↦ isBadSubcube K M N g s r ∧
      ∀ r', isBadSubcube K M N g s r' →
        TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r)
    (fun _ ↦ Classical.propDecidable _)
    (treeCubes K M (N + 1))

private lemma mem_stoppingChildren_iff {K : ℤ} {M : Fin d → ℤ} {N : ℕ} {g : (Fin d → ℝ) → ℝ}
    {s r : ℤ × (Fin d → ℤ)} :
    r ∈ stoppingChildren K M N g s ↔
      isBadSubcube K M N g s r ∧
        ∀ r', isBadSubcube K M N g s r' →
          TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r := by
  unfold stoppingChildren
  exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1.1, h⟩⟩

private lemma pairwiseDisjoint_stoppingChildren (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    (stoppingChildren K M N g s : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
      (fun r ↦ TauCeti.dyadicCube r.1 r.2) := by
  intro r₁ hr₁ r₂ hr₂ hne
  obtain ⟨hb₁, hm₁⟩ := mem_stoppingChildren_iff.mp hr₁
  obtain ⟨hb₂, hm₂⟩ := mem_stoppingChildren_iff.mp hr₂
  by_cases hle : r₁.1 ≤ r₂.1
  · exact (TauCeti.dyadicCube_subset_or_disjoint hle r₁.2 r₂.2).resolve_left fun hsub ↦
      hne (hm₁ r₂ hb₂ hsub).symm
  · exact ((TauCeti.dyadicCube_subset_or_disjoint (by omega) r₂.2 r₁.2).resolve_left
      fun hsub ↦ hne (hm₂ r₁ hb₁ hsub)).symm

private lemma dyadicParent_props [NeZero d] {r s : ℤ × (Fin d → ℤ)}
    (hss : TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube s.1 s.2) :
    let p : ℤ × (Fin d → ℤ) := (r.1 + 1, fun i ↦ r.2 i / 2)
    TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube p.1 p.2 ∧
      TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube s.1 s.2 ∧
      (∃ ε : Fin d → Bool, TauCeti.dyadicCube r.1 r.2 = dyadicChildCube p.1 p.2 ε) ∧
      volume.real (TauCeti.dyadicCube p.1 p.2) =
        (2 : ℝ) ^ d * volume.real (TauCeti.dyadicCube r.1 r.2) := by
  intro p
  have hp1 : p.1 = r.1 + 1 := rfl
  have hlt : r.1 < s.1 := (dyadicCube_ssubset_iff_lt' hss.1).mp hss
  obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty r.1 r.2
  have hxp : x ∈ TauCeti.dyadicCube p.1 p.2 := by
    change x ∈ TauCeti.dyadicCube (r.1 + 1) (fun i ↦ r.2 i / 2)
    rw [TauCeti.mem_dyadicCube, TauCeti.dyadicIndex_add_one, TauCeti.mem_dyadicCube.mp hx]
  have hrp_sub : TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube p.1 p.2 :=
    (TauCeti.dyadicCube_subset_or_disjoint (by omega) r.2 p.2).resolve_right fun hd ↦
      Set.disjoint_left.mp hd hx hxp
  have hrp_ss : TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube p.1 p.2 :=
    (dyadicCube_ssubset_iff_lt' hrp_sub).mpr (by omega)
  have hps_sub : TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube s.1 s.2 :=
    (TauCeti.dyadicCube_subset_or_disjoint (by omega) p.2 s.2).resolve_right fun hd ↦
      Set.disjoint_left.mp hd hxp (hss.1 hx)
  obtain ⟨ε, hxε⟩ := Set.mem_iUnion.mp (iUnion_dyadicChildCube p.1 p.2 ▸ hrp_sub hx)
  have hchild_eq : TauCeti.dyadicCube r.1 r.2 = dyadicChildCube p.1 p.2 ε := by
    rw [dyadicChildCube_def] at hxε ⊢
    have h1 : p.1 - 1 = r.1 := by omega
    rw [h1] at hxε ⊢
    congr 1
    by_contra hne
    exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx hxε
  have hvol : volume.real (TauCeti.dyadicCube p.1 p.2) =
      (2 : ℝ) ^ d * volume.real (TauCeti.dyadicCube r.1 r.2) := by
    rw [volume_real_dyadicCube, volume_real_dyadicCube, hp1, zpow_add_one₀ two_ne_zero, mul_pow]
    ring
  exact ⟨hrp_ss, hps_sub, ⟨ε, hchild_eq⟩, hvol⟩

private lemma absAvg_le_two_pow_mul_parent [NeZero d] {K : ℤ} {M : Fin d → ℤ}
    {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (TauCeti.dyadicCube K M) volume)
    {r s : ℤ × (Fin d → ℤ)}
    (hs_sub : TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    (hss : TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube s.1 s.2) :
    let p : ℤ × (Fin d → ℤ) := (r.1 + 1, fun i ↦ r.2 i / 2)
    absAvg g r ≤ (2 : ℝ) ^ d * absAvg g p := by
  intro p
  obtain ⟨hrp_ss, hps_sub, -, hvol⟩ := dyadicParent_props hss
  have hp_int : IntegrableOn (fun y ↦ |g y|) (TauCeti.dyadicCube p.1 p.2) volume :=
    (hg.mono_set (hps_sub.trans hs_sub)).norm
  have hint_le : ∫ y in TauCeti.dyadicCube r.1 r.2, |g y| ∂volume ≤
      ∫ y in TauCeti.dyadicCube p.1 p.2, |g y| ∂volume :=
    setIntegral_mono_set hp_int (.of_forall fun _ ↦ abs_nonneg _) hrp_ss.1.eventuallySubset
  have hmul : volume.real (TauCeti.dyadicCube r.1 r.2) * absAvg g r ≤
      volume.real (TauCeti.dyadicCube r.1 r.2) * ((2 : ℝ) ^ d * absAvg g p) := by
    calc volume.real (TauCeti.dyadicCube r.1 r.2) * absAvg g r
        = ∫ y in TauCeti.dyadicCube r.1 r.2, |g y| ∂volume := mul_absAvg_eq_setIntegral g r
      _ ≤ ∫ y in TauCeti.dyadicCube p.1 p.2, |g y| ∂volume := hint_le
      _ = volume.real (TauCeti.dyadicCube p.1 p.2) * absAvg g p :=
          (mul_absAvg_eq_setIntegral g p).symm
      _ = volume.real (TauCeti.dyadicCube r.1 r.2) * ((2 : ℝ) ^ d * absAvg g p) := by
          rw [hvol]; ring
  exact le_of_mul_le_mul_left hmul (volume_real_dyadicCube_pos r.1 r.2)

private lemma sum_volume_real_stoppingChildren_le_half [NeZero d] {K : ℤ} {M : Fin d → ℤ} {N : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (TauCeti.dyadicCube K M) volume)
    {s : ℤ × (Fin d → ℤ)} (hs : s ∈ treeCubes K M (N + 1)) :
    (∑ r ∈ stoppingChildren K M N g s, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
      volume.real (TauCeti.dyadicCube s.1 s.2) / 2 := by
  classical
  obtain ⟨hs_lo, hs_sub⟩ := (mem_treeCubes_iff K M (N + 1)).mp hs
  have hg_s : IntegrableOn g (TauCeti.dyadicCube s.1 s.2) volume := hg.mono_set hs_sub
  have hg_abs_s : IntegrableOn (fun y ↦ |g y|) (TauCeti.dyadicCube s.1 s.2) volume := hg_s.norm
  rcases eq_or_lt_of_le (absAvg_nonneg g s) with h0 | hpos
  · have hint0 : ∫ y in TauCeti.dyadicCube s.1 s.2, |g y| ∂volume = 0 := by
      rw [← mul_absAvg_eq_setIntegral, ← h0, mul_zero]
    have hae0_abs : (fun y ↦ |g y|) =ᵐ[volume.restrict (TauCeti.dyadicCube s.1 s.2)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hg_abs_s).mp hint0
    have hae0 : g =ᵐ[volume.restrict (TauCeti.dyadicCube s.1 s.2)] 0 :=
      hae0_abs.mono fun _ hy ↦ abs_eq_zero.mp hy
    have hemp : stoppingChildren K M N g s = ∅ := by
      ext r
      simp only [Finset.notMem_empty, iff_false]
      intro hr
      obtain ⟨⟨_, hss, hbad⟩, -⟩ := mem_stoppingChildren_iff.mp hr
      rcases hbad with h1 | h2
      · rw [← h0, mul_zero] at h1
        have hr0 : absAvg g r = 0 := by
          rw [absAvg, setAverage_eq,
            integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hss.1 hae0_abs)]
          simp
        exact lt_irrefl 0 (hr0 ▸ h1)
      · rw [← h0, mul_zero, zero_pow two_ne_zero] at h2
        have hsq0 : strictSquareSum K M N g s r = 0 := by
          rw [strictSquareSum_eq_filter]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hqs := (Finset.mem_filter.mp hq).2.2
          have hdiff0 : dyadicDiff q.1 q.2 g (cubeCentre r) = 0 := by
            have havg_p : ⨍ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume = 0 := by
              rw [setAverage_eq, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hqs hae0)]
              simp
            have havg_c : ∀ ε : Fin d → Bool,
                ⨍ y in dyadicChildCube q.1 q.2 ε, g y ∂volume = 0 := fun ε ↦ by
              have hcs : dyadicChildCube q.1 q.2 ε ⊆ TauCeti.dyadicCube s.1 s.2 :=
                (iUnion_dyadicChildCube q.1 q.2 ▸ Set.subset_iUnion _ ε).trans hqs
              rw [setAverage_eq, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hcs hae0)]
              simp
            rw [dyadicDiff_def, havg_p, Set.indicator_zero, sub_zero]
            exact Finset.sum_eq_zero fun ε _ ↦ by rw [havg_c ε, Set.indicator_zero]
          simp [hdiff0]
        exact lt_irrefl 0 (hsq0 ▸ h2)
    rw [hemp, Finset.sum_empty]
    positivity
  · let C := stoppingChildren K M N g s
    let C₁ := C.filter fun r ↦ 4 * absAvg g s < absAvg g r
    let C₂ := C.filter fun r ↦ ¬ (4 * absAvg g s < absAvg g r)
    have hsplit_sum : (∑ r ∈ C, volume.real (TauCeti.dyadicCube r.1 r.2)) =
        (∑ r ∈ C₁, volume.real (TauCeti.dyadicCube r.1 r.2)) +
          (∑ r ∈ C₂, volume.real (TauCeti.dyadicCube r.1 r.2)) :=
      (Finset.sum_filter_add_sum_filter_not C (fun r ↦ 4 * absAvg g s < absAvg g r) _).symm
    have hdisjC := pairwiseDisjoint_stoppingChildren K M N g s
    have hC₁_le : (∑ r ∈ C₁, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
        volume.real (TauCeti.dyadicCube s.1 s.2) / 4 := by
      have hdisj₁ : (C₁ : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
          (fun r ↦ TauCeti.dyadicCube r.1 r.2) :=
        hdisjC.subset fun _ hr ↦ (Finset.mem_filter.mp hr).1
      have hsub₁ : (⋃ r ∈ C₁, TauCeti.dyadicCube r.1 r.2) ⊆ TauCeti.dyadicCube s.1 s.2 :=
        Set.iUnion₂_subset fun r hr ↦
          (mem_stoppingChildren_iff.mp (Finset.mem_filter.mp hr).1).1.2.1.1
      have hmul : 4 * absAvg g s * (∑ r ∈ C₁, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
          volume.real (TauCeti.dyadicCube s.1 s.2) * absAvg g s := by
        rw [Finset.mul_sum]
        calc ∑ r ∈ C₁, 4 * absAvg g s * volume.real (TauCeti.dyadicCube r.1 r.2)
            ≤ ∑ r ∈ C₁, volume.real (TauCeti.dyadicCube r.1 r.2) * absAvg g r := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hgt := (Finset.mem_filter.mp hr).2
              nlinarith [volume_real_dyadicCube_pos r.1 r.2]
          _ = ∑ r ∈ C₁, ∫ y in TauCeti.dyadicCube r.1 r.2, |g y| ∂volume :=
              Finset.sum_congr rfl fun r _ ↦ mul_absAvg_eq_setIntegral g r
          _ = ∫ y in (⋃ r ∈ C₁, TauCeti.dyadicCube r.1 r.2), |g y| ∂volume :=
              (integral_biUnion_finset C₁
                (fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2) hdisj₁
                fun r hr ↦ hg_abs_s.mono_set
                  (mem_stoppingChildren_iff.mp (Finset.mem_filter.mp hr).1).1.2.1.1).symm
          _ ≤ ∫ y in TauCeti.dyadicCube s.1 s.2, |g y| ∂volume :=
              setIntegral_mono_set hg_abs_s (.of_forall fun _ ↦ abs_nonneg _)
                hsub₁.eventuallySubset
          _ = volume.real (TauCeti.dyadicCube s.1 s.2) * absAvg g s :=
              (mul_absAvg_eq_setIntegral g s).symm
      nlinarith
    have hC₂_le : (∑ r ∈ C₂, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
        volume.real (TauCeti.dyadicCube s.1 s.2) / 4 := by
      let B₁ := (treeCubes K M (N + 1)).filter fun p ↦
        TauCeti.dyadicCube p.1 p.2 ⊂ TauCeti.dyadicCube s.1 s.2 ∧ 4 * absAvg g s < absAvg g p
      let M₁' := B₁.filter fun p ↦
        ∀ p' ∈ B₁, TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube p'.1 p'.2 → p' = p
      let Leaves := ((treeCubes K M (N + 1)).filter fun l ↦
        l.1 = K - ((N + 1 : ℕ) : ℤ) ∧
          TauCeti.dyadicCube l.1 l.2 ⊆ TauCeti.dyadicCube s.1 s.2).filter fun l ↦
        ∀ p ∈ M₁', ¬ (TauCeti.dyadicCube l.1 l.2 ⊆ TauCeti.dyadicCube p.1 p.2)
      let P := M₁' ∪ Leaves
      have hM₁'_disj : (M₁' : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
          (fun p ↦ TauCeti.dyadicCube p.1 p.2) := by
        intro p₁ hp₁ p₂ hp₂ hne
        obtain ⟨hb₁, hm₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hb₂, hm₂⟩ := Finset.mem_filter.mp hp₂
        by_cases hle : p₁.1 ≤ p₂.1
        · exact (TauCeti.dyadicCube_subset_or_disjoint hle p₁.2 p₂.2).resolve_left fun hsub ↦
            hne (hm₁ p₂ hb₂ hsub).symm
        · exact ((TauCeti.dyadicCube_subset_or_disjoint (by omega) p₂.2 p₁.2).resolve_left
            fun hsub ↦ hne (hm₂ p₁ hb₁ hsub)).symm
      have hP_disj : (P : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
          (fun u ↦ TauCeti.dyadicCube u.1 u.2) := by
        intro u₁ hu₁ u₂ hu₂ hne
        rcases Finset.mem_union.mp hu₁ with h1M | h1L <;>
          rcases Finset.mem_union.mp hu₂ with h2M | h2L
        · exact hM₁'_disj h1M h2M hne
        · have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2L).1).2.1
          have hp1 := ((mem_treeCubes_iff K M (N + 1)).mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1M).1).1).1
          exact ((TauCeti.dyadicCube_subset_or_disjoint (by omega) u₂.2 u₁.2).resolve_left
            fun hsub ↦ (Finset.mem_filter.mp h2L).2 u₁ h1M hsub).symm
        · have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1L).1).2.1
          have hp1 := ((mem_treeCubes_iff K M (N + 1)).mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2M).1).1).1
          exact (TauCeti.dyadicCube_subset_or_disjoint (by omega) u₁.2 u₂.2).resolve_left
            fun hsub ↦ (Finset.mem_filter.mp h1L).2 u₂ h2M hsub
        · have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1L).1).2.1
          have hl2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2L).1).2.1
          have hm_ne : u₁.2 ≠ u₂.2 := fun hm ↦ hne (Prod.ext (hl1.trans hl2.symm) hm)
          change Disjoint (TauCeti.dyadicCube u₁.1 u₁.2) (TauCeti.dyadicCube u₂.1 u₂.2)
          rw [hl1, hl2]
          exact TauCeti.disjoint_dyadicCube.mpr hm_ne
      have hP_union : (⋃ u ∈ P, TauCeti.dyadicCube u.1 u.2) = TauCeti.dyadicCube s.1 s.2 := by
        ext x
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨u, huP, hxu⟩
          rcases Finset.mem_union.mp huP with huM | huL
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2.1.1 hxu
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp huL).1).2.2 hxu
        · intro hxs
          by_cases hex : ∃ p ∈ M₁', x ∈ TauCeti.dyadicCube p.1 p.2
          · obtain ⟨p, hp, hxp⟩ := hex
            exact ⟨p, Finset.mem_union_left _ hp, hxp⟩
          · push Not at hex
            let k₀ := K - ((N + 1 : ℕ) : ℤ)
            let l : ℤ × (Fin d → ℤ) := (k₀, TauCeti.dyadicIndex k₀ x)
            have hl1 : l.1 = K - ((N + 1 : ℕ) : ℤ) := rfl
            have hxl : x ∈ TauCeti.dyadicCube l.1 l.2 := TauCeti.mem_dyadicCube_dyadicIndex k₀ x
            have hls : TauCeti.dyadicCube l.1 l.2 ⊆ TauCeti.dyadicCube s.1 s.2 :=
              (TauCeti.dyadicCube_subset_or_disjoint (by omega) l.2 s.2).resolve_right fun hd ↦
                Set.disjoint_left.mp hd hxl hxs
            have hl_tree : l ∈ treeCubes K M (N + 1) :=
              (mem_treeCubes_iff K M (N + 1)).mpr ⟨le_rfl, hls.trans hs_sub⟩
            have hlL : l ∈ Leaves := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hl_tree, rfl, hls⟩, fun p hp hsub ↦ hex p hp (hsub hxl)⟩
            exact ⟨l, Finset.mem_union_right _ hlL, hxl⟩
      let h : (Fin d → ℝ) → ℝ := fun x ↦
        ∑ u ∈ P, (TauCeti.dyadicCube u.1 u.2).indicator
          (fun _ ↦ ⨍ y in TauCeti.dyadicCube u.1 u.2, g y ∂volume) x
      have hh_meas : Measurable h := Finset.measurable_sum P fun u _ ↦
        measurable_const.indicator (TauCeti.measurableSet_dyadicCube u.1 u.2)
      have hh_bound : ∀ x, |h x| ≤ 4 * (2 : ℝ) ^ d * absAvg g s := by
        intro x
        by_cases hxP : ∃ u ∈ P, x ∈ TauCeti.dyadicCube u.1 u.2
        · obtain ⟨u, huP, hxu⟩ := hxP
          have hsingle : h x = ⨍ y in TauCeti.dyadicCube u.1 u.2, g y ∂volume := by
            dsimp only [h]
            rw [Finset.sum_eq_single u
              (fun u' hu' hne ↦ Set.indicator_of_notMem
                (Set.disjoint_left.mp (hP_disj huP hu' hne.symm) hxu) _)
              (fun hnot ↦ (hnot huP).elim), Set.indicator_of_mem hxu]
          rw [hsingle]
          have hu_abs : absAvg g u ≤ 4 * (2 : ℝ) ^ d * absAvg g s := by
            rcases Finset.mem_union.mp huP with huM | huL
            · have hss_u := (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2.1
              have hu_tree := (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).1
              have hlo_u := ((mem_treeCubes_iff K M (N + 1)).mp hu_tree).1
              obtain ⟨hup_ss, hups_sub, -, -⟩ := dyadicParent_props hss_u
              let up : ℤ × (Fin d → ℤ) := (u.1 + 1, fun i ↦ u.2 i / 2)
              have hup1 : up.1 = u.1 + 1 := rfl
              have hup_avg : absAvg g up ≤ 4 * absAvg g s := by
                rcases eq_or_lt_of_le (dyadicCube_le_of_subset' hups_sub) with heq_k | hlt_k
                · have heq : up = s := by
                    obtain ⟨z, hz⟩ := TauCeti.dyadicCube_nonempty up.1 up.2
                    have hzs : z ∈ TauCeti.dyadicCube up.1 s.2 := heq_k ▸ hups_sub hz
                    have hm : up.2 = s.2 := by
                      by_contra hne
                      exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hz hzs
                    exact Prod.ext heq_k hm
                  rw [heq]; linarith
                · by_contra hgt
                  push Not at hgt
                  have hup_tree : up ∈ treeCubes K M (N + 1) :=
                    (mem_treeCubes_iff K M (N + 1)).mpr ⟨by omega, hups_sub.trans hs_sub⟩
                  have hup_B₁ : up ∈ B₁ := Finset.mem_filter.mpr
                    ⟨hup_tree, (dyadicCube_ssubset_iff_lt' hups_sub).mpr hlt_k, hgt⟩
                  have heq := (Finset.mem_filter.mp huM).2 up hup_B₁ hup_ss.1
                  have : up.1 = u.1 := congrArg Prod.fst heq
                  omega
              have hle := absAvg_le_two_pow_mul_parent hg hs_sub hss_u
              calc absAvg g u ≤ (2 : ℝ) ^ d * absAvg g up := hle
                _ ≤ (2 : ℝ) ^ d * (4 * absAvg g s) :=
                    mul_le_mul_of_nonneg_left hup_avg (by positivity)
                _ = 4 * (2 : ℝ) ^ d * absAvg g s := by ring
            · have hus := (Finset.mem_filter.mp (Finset.mem_filter.mp huL).1).2.2
              have hle_u : absAvg g u ≤ 4 * absAvg g s := by
                rcases eq_or_lt_of_le (dyadicCube_le_of_subset' hus) with heq_k | hlt_k
                · have heq : u = s := by
                    obtain ⟨z, hz⟩ := TauCeti.dyadicCube_nonempty u.1 u.2
                    have hzs : z ∈ TauCeti.dyadicCube u.1 s.2 := heq_k ▸ hus hz
                    have hm : u.2 = s.2 := by
                      by_contra hne
                      exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hz hzs
                    exact Prod.ext heq_k hm
                  rw [heq]; linarith
                · by_contra hgt
                  push Not at hgt
                  have hu_tree := (Finset.mem_filter.mp (Finset.mem_filter.mp huL).1).1
                  have hu_B₁ : u ∈ B₁ := Finset.mem_filter.mpr
                    ⟨hu_tree, (dyadicCube_ssubset_iff_lt' hus).mpr hlt_k, hgt⟩
                  obtain ⟨p, hpB₁, hup, hpmax⟩ := exists_maximal_cube_in_finset hu_B₁
                  exact (Finset.mem_filter.mp huL).2 p (Finset.mem_filter.mpr ⟨hpB₁, hpmax⟩) hup
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two
              nlinarith
          exact abs_setAverage_le_absAvg.trans hu_abs
        · push Not at hxP
          have h0_x : h x = 0 := Finset.sum_eq_zero fun u hu ↦
            Set.indicator_of_notMem (hxP u hu) _
          rw [h0_x, abs_zero]
          positivity
      have hint_eq_of_not_ssubset : ∀ c ∈ treeCubes K M (N + 1),
          TauCeti.dyadicCube c.1 c.2 ⊆ TauCeti.dyadicCube s.1 s.2 →
          (∀ p ∈ M₁', ¬ (TauCeti.dyadicCube c.1 c.2 ⊂ TauCeti.dyadicCube p.1 p.2)) →
          (⨍ y in TauCeti.dyadicCube c.1 c.2, h y ∂volume) =
            ⨍ y in TauCeti.dyadicCube c.1 c.2, g y ∂volume := by
        intro c hc_tree hcs hnot_ss
        rw [setAverage_eq, setAverage_eq]
        congr 1
        let Pc := P.filter fun u ↦ TauCeti.dyadicCube u.1 u.2 ⊆ TauCeti.dyadicCube c.1 c.2
        have hPc_union : (⋃ u ∈ Pc, TauCeti.dyadicCube u.1 u.2) = TauCeti.dyadicCube c.1 c.2 := by
          ext x
          simp only [Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨u, huPc, hxu⟩
            exact (Finset.mem_filter.mp huPc).2 hxu
          · intro hxc
            obtain ⟨u, huP, hxu⟩ := Set.mem_iUnion₂.mp (hP_union ▸ hcs hxc)
            refine ⟨u, Finset.mem_filter.mpr ⟨huP, ?_⟩, hxu⟩
            rcases Finset.mem_union.mp huP with huM | huL
            · by_cases hle : u.1 ≤ c.1
              · exact (TauCeti.dyadicCube_subset_or_disjoint hle u.2 c.2).resolve_right fun hd ↦
                  Set.disjoint_left.mp hd hxu hxc
              · have hc_sub_u : TauCeti.dyadicCube c.1 c.2 ⊆ TauCeti.dyadicCube u.1 u.2 :=
                  (TauCeti.dyadicCube_subset_or_disjoint (by omega) c.2 u.2).resolve_right fun hd ↦
                    Set.disjoint_left.mp hd hxc hxu
                exact (hnot_ss u huM ((dyadicCube_ssubset_iff_lt' hc_sub_u).mpr (by omega))).elim
            · have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp huL).1).2.1
              have hc1 := ((mem_treeCubes_iff K M (N + 1)).mp hc_tree).1
              exact (TauCeti.dyadicCube_subset_or_disjoint (by omega) u.2 c.2).resolve_right
                fun hd ↦ Set.disjoint_left.mp hd hxu hxc
        have hPc_disj : (Pc : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
            (fun u ↦ TauCeti.dyadicCube u.1 u.2) :=
          hP_disj.subset fun _ hu ↦ (Finset.mem_filter.mp hu).1
        have hh_int : IntegrableOn h (TauCeti.dyadicCube c.1 c.2) volume :=
          IntegrableOn.of_bound (TauCeti.volume_dyadicCube_ne_top c.1 c.2).lt_top
            hh_meas.aestronglyMeasurable (4 * (2 : ℝ) ^ d * absAvg g s)
            (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh_bound x)
        conv_lhs => rw [← hPc_union]
        conv_rhs => rw [← hPc_union]
        rw [integral_biUnion_finset Pc (fun u _ ↦ TauCeti.measurableSet_dyadicCube u.1 u.2)
            hPc_disj (fun u hu ↦ hh_int.mono_set (Finset.mem_filter.mp hu).2),
          integral_biUnion_finset Pc (fun u _ ↦ TauCeti.measurableSet_dyadicCube u.1 u.2)
            hPc_disj (fun u hu ↦ hg_s.mono_set ((Finset.mem_filter.mp hu).2.trans hcs))]
        refine Finset.sum_congr rfl fun u huPc ↦ ?_
        have huP := (Finset.mem_filter.mp huPc).1
        have hcongr : ∀ x ∈ TauCeti.dyadicCube u.1 u.2,
            h x = ⨍ y in TauCeti.dyadicCube u.1 u.2, g y ∂volume := fun x hxu ↦ by
          dsimp only [h]
          rw [Finset.sum_eq_single u
            (fun u' hu' hne ↦ Set.indicator_of_notMem
              (Set.disjoint_left.mp (hP_disj huP hu' hne.symm) hxu) _)
            (fun hnot ↦ (hnot huP).elim), Set.indicator_of_mem hxu]
        rw [setIntegral_congr_fun (TauCeti.measurableSet_dyadicCube u.1 u.2) hcongr,
          setIntegral_const, smul_eq_mul, setAverage_eq, smul_eq_mul,
          mul_inv_cancel_left₀ (volume_real_dyadicCube_pos u.1 u.2).ne']
      have hpt_C₂ : ∀ r ∈ C₂, ∀ x ∈ TauCeti.dyadicCube r.1 r.2,
          ENNReal.ofReal ((8 * (2 : ℝ) ^ d * absAvg g s) ^ 2) ≤
            (eDyadicSquareFunction (TauCeti.dyadicCube s.1 s.2) h x) ^ (2 : ℝ) := by
        intro r hrC₂ x hxr
        obtain ⟨hrC, hnot1⟩ := Finset.mem_filter.mp hrC₂
        obtain ⟨⟨_, hss_r, hbad_r⟩, hmax_r⟩ := mem_stoppingChildren_iff.mp hrC
        have hsq_gt : (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 < strictSquareSum K M N g s r :=
          hbad_r.resolve_left hnot1
        let Qset := (treeCubes K M N).filter fun q ↦
          TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube q.1 q.2 ∧
            TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2
        have hdiff_eq : ∀ q ∈ Qset,
            dyadicDiff q.1 q.2 g (cubeCentre r) = dyadicDiff q.1 q.2 h x := by
          intro q hq
          obtain ⟨hqN, hrq_ss, hqs⟩ := Finset.mem_filter.mp hq
          rw [← dyadicDiff_eq_on_ssubset hrq_ss g hxr]
          obtain ⟨hq_lo, hq_sub⟩ := (mem_treeCubes_iff K M N).mp hqN
          have hnot_q_sub_M₁ : ∀ p ∈ M₁',
              ¬ (TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube p.1 p.2) := by
            intro p hpM hqp
            obtain ⟨hpB₁, -⟩ := Finset.mem_filter.mp hpM
            obtain ⟨hp_tree, hps_ss, hp_gt⟩ := Finset.mem_filter.mp hpB₁
            have hp_bad : isBadSubcube K M N g s p := ⟨hp_tree, hps_ss, Or.inl hp_gt⟩
            have heq := hmax_r p hp_bad (hrq_ss.1.trans hqp)
            exact hrq_ss.2 (heq ▸ hqp)
          have hq_tree' : q ∈ treeCubes K M (N + 1) :=
            (mem_treeCubes_iff K M (N + 1)).mpr ⟨by omega, hq_sub⟩
          have havg_q := hint_eq_of_not_ssubset q hq_tree' hqs fun p hp hss ↦
            hnot_q_sub_M₁ p hp hss.1
          have havg_ch : ∀ ε : Fin d → Bool,
              (⨍ y in dyadicChildCube q.1 q.2 ε, h y ∂volume) =
                ⨍ y in dyadicChildCube q.1 q.2 ε, g y ∂volume := by
            intro ε
            let ch : ℤ × (Fin d → ℤ) := (q.1 - 1, fun i ↦ 2 * q.2 i + if ε i then 1 else 0)
            have hch1 : ch.1 = q.1 - 1 := rfl
            have hch_sub_q : TauCeti.dyadicCube ch.1 ch.2 ⊆ TauCeti.dyadicCube q.1 q.2 := by
              change dyadicChildCube q.1 q.2 ε ⊆ _
              exact iUnion_dyadicChildCube q.1 q.2 ▸ Set.subset_iUnion _ ε
            have hch_tree : ch ∈ treeCubes K M (N + 1) :=
              (mem_treeCubes_iff K M (N + 1)).mpr ⟨by omega, hch_sub_q.trans hq_sub⟩
            refine hint_eq_of_not_ssubset ch hch_tree (hch_sub_q.trans hqs) fun p hp hss ↦ ?_
            have hlt_p : ch.1 < p.1 := (dyadicCube_ssubset_iff_lt' hss.1).mp hss
            obtain ⟨z, hz⟩ := TauCeti.dyadicCube_nonempty ch.1 ch.2
            have hqp : TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube p.1 p.2 :=
              (TauCeti.dyadicCube_subset_or_disjoint (by omega) q.2 p.2).resolve_right fun hd ↦
                Set.disjoint_left.mp hd (hch_sub_q hz) (hss.1 hz)
            exact hnot_q_sub_M₁ p hp hqp
          rw [dyadicDiff_def, dyadicDiff_def, havg_q]
          congr 1
          exact Finset.sum_congr rfl fun ε _ ↦ by rw [havg_ch ε]
        have hsum_eq : strictSquareSum K M N g s r =
            ∑ q ∈ Qset, (dyadicDiff q.1 q.2 h x) ^ 2 := by
          rw [strictSquareSum_eq_filter]
          exact Finset.sum_congr rfl fun q hq ↦ by rw [hdiff_eq q hq]
        rw [eDyadicSquareFunction_def, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
          ENNReal.rpow_one]
        refine (ENNReal.ofReal_le_ofReal hsq_gt.le).trans ?_
        rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        have hterm_eq : ∀ q ∈ Qset, ENNReal.ofReal ((dyadicDiff q.1 q.2 h x) ^ 2) =
            if TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2 then
              ENNReal.ofReal ((dyadicDiff q.1 q.2 h x) ^ 2) else 0 :=
          fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2.2]
        rw [Finset.sum_congr rfl hterm_eq]
        exact sum_le_tsum Qset
      have hdisj₂ : (C₂ : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
          (fun r ↦ TauCeti.dyadicCube r.1 r.2) :=
        hdisjC.subset fun _ hr ↦ (Finset.mem_filter.mp hr).1
      have hsub₂ : (⋃ r ∈ C₂, TauCeti.dyadicCube r.1 r.2) ⊆ TauCeti.dyadicCube s.1 s.2 :=
        Set.iUnion₂_subset fun r hr ↦
          (mem_stoppingChildren_iff.mp (Finset.mem_filter.mp hr).1).1.2.1.1
      have hbessel := lintegral_sq_eDyadicSquareFunction_le
        (TauCeti.measurableSet_dyadicCube s.1 s.2) hh_meas.aestronglyMeasurable
      have hlhs : ENNReal.ofReal ((8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 *
            ∑ r ∈ C₂, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
          ENNReal.ofReal ((4 * (2 : ℝ) ^ d * absAvg g s) ^ 2 *
            volume.real (TauCeti.dyadicCube s.1 s.2)) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            (volume_real_dyadicCube_pos _ _).le, Finset.mul_sum]
        calc ∑ r ∈ C₂, ENNReal.ofReal ((8 * (2 : ℝ) ^ d * absAvg g s) ^ 2) *
                ENNReal.ofReal (volume.real (TauCeti.dyadicCube r.1 r.2))
            = ∑ r ∈ C₂, ∫⁻ _ in TauCeti.dyadicCube r.1 r.2,
                ENNReal.ofReal ((8 * (2 : ℝ) ^ d * absAvg g s) ^ 2) ∂volume := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [setLIntegral_const, measureReal_def,
                ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top r.1 r.2)]
          _ ≤ ∑ r ∈ C₂, ∫⁻ x in TauCeti.dyadicCube r.1 r.2,
                (eDyadicSquareFunction (TauCeti.dyadicCube s.1 s.2) h x) ^ (2 : ℝ) ∂volume :=
              Finset.sum_le_sum fun r hr ↦ setLIntegral_mono
                ((measurable_eDyadicSquareFunction _ h).pow_const (2 : ℝ)) (hpt_C₂ r hr)
          _ = ∫⁻ x in (⋃ r ∈ C₂, TauCeti.dyadicCube r.1 r.2),
                (eDyadicSquareFunction (TauCeti.dyadicCube s.1 s.2) h x) ^ (2 : ℝ) ∂volume :=
              (lintegral_biUnion_finset hdisj₂
                (fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2) _).symm
          _ ≤ ∫⁻ x in TauCeti.dyadicCube s.1 s.2,
                (eDyadicSquareFunction (TauCeti.dyadicCube s.1 s.2) h x) ^ (2 : ℝ) ∂volume :=
              lintegral_mono_set hsub₂
          _ ≤ ∫⁻ x in TauCeti.dyadicCube s.1 s.2, ENNReal.ofReal ((h x) ^ 2) ∂volume := hbessel
          _ ≤ ∫⁻ _ in TauCeti.dyadicCube s.1 s.2,
                ENNReal.ofReal ((4 * (2 : ℝ) ^ d * absAvg g s) ^ 2) ∂volume := by
              refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
              rw [← sq_abs (h x)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hh_bound x) 2
          _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ d * absAvg g s) ^ 2 *
                volume.real (TauCeti.dyadicCube s.1 s.2)) := by
              rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity), measureReal_def,
                ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top s.1 s.2)]
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlhs
      have hpos_sq : 0 < (4 * (2 : ℝ) ^ d * absAvg g s) ^ 2 := by positivity
      have h84 : (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 =
          4 * (4 * (2 : ℝ) ^ d * absAvg g s) ^ 2 := by ring
      nlinarith
    linarith

private noncomputable def stoppingRegime (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : Finset (ℤ × (Fin d → ℤ)) :=
  @Finset.filter (ℤ × (Fin d → ℤ))
    (fun q ↦ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2 ∧
      ∀ r ∈ stoppingChildren K M N g s, ¬ (TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2))
    (fun _ ↦ Classical.propDecidable _)
    (treeCubes K M N)

private lemma mem_stoppingRegime_iff {K : ℤ} {M : Fin d → ℤ} {N : ℕ} {g : (Fin d → ℝ) → ℝ}
    {s q : ℤ × (Fin d → ℤ)} :
    q ∈ stoppingRegime K M N g s ↔
      q ∈ treeCubes K M N ∧
        TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2 ∧
        ∀ r ∈ stoppingChildren K M N g s,
          ¬ (TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2) := by
  unfold stoppingRegime
  exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).trans
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

private lemma sum_sq_stoppingRegime_le [NeZero d] {K : ℤ} {M : Fin d → ℤ} {N : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (TauCeti.dyadicCube K M) volume)
    {s : ℤ × (Fin d → ℤ)} (hs : s ∈ treeCubes K M (N + 1)) (x : Fin d → ℝ) :
    (∑ q ∈ stoppingRegime K M N g s, (dyadicDiff q.1 q.2 g x) ^ 2) ≤
      128 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 *
        (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  obtain ⟨hs_lo, hs_sub⟩ := (mem_treeCubes_iff K M (N + 1)).mp hs
  by_cases hxs : x ∈ TauCeti.dyadicCube s.1 s.2
  · rw [Set.indicator_of_mem hxs, mul_one]
    by_cases hxr_ex : ∃ r ∈ stoppingChildren K M N g s, x ∈ TauCeti.dyadicCube r.1 r.2
    · obtain ⟨r, hr_stop, hxr⟩ := hxr_ex
      obtain ⟨⟨hr_tree, hss_r, -⟩, hmax_r⟩ := mem_stoppingChildren_iff.mp hr_stop
      have hr_lo := ((mem_treeCubes_iff K M (N + 1)).mp hr_tree).1
      obtain ⟨hrp_ss, hps_sub, ⟨ε, hchild_eq⟩, -⟩ := dyadicParent_props hss_r
      let p : ℤ × (Fin d → ℤ) := (r.1 + 1, fun i ↦ r.2 i / 2)
      have hp1 : p.1 = r.1 + 1 := rfl
      let Qp := (treeCubes K M N).filter fun q ↦
        TauCeti.dyadicCube p.1 p.2 ⊂ TauCeti.dyadicCube q.1 q.2 ∧
          TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2
      have hsub_reg : (stoppingRegime K M N g s).filter
          (fun q ↦ x ∈ TauCeti.dyadicCube q.1 q.2) ⊆ insert p Qp := by
        intro q hq
        obtain ⟨hq_reg, hxq⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqN, hqs, hnot_r⟩ := mem_stoppingRegime_iff.mp hq_reg
        have hrq_ss : TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube q.1 q.2 := by
          by_cases hle : q.1 ≤ r.1
          · exact (hnot_r r hr_stop
              ((TauCeti.dyadicCube_subset_or_disjoint hle q.2 r.2).resolve_right
                fun hd ↦ Set.disjoint_left.mp hd hxq hxr)).elim
          · have hrq_sub := (TauCeti.dyadicCube_subset_or_disjoint (by omega) r.2 q.2).resolve_right
              fun hd ↦ Set.disjoint_left.mp hd hxr hxq
            exact (dyadicCube_ssubset_iff_lt' hrq_sub).mpr (by omega)
        have hrq_lt : r.1 < q.1 := (dyadicCube_ssubset_iff_lt' hrq_ss.1).mp hrq_ss
        have hpq_sub : TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.1 q.2 :=
          (TauCeti.dyadicCube_subset_or_disjoint (by omega) p.2 q.2).resolve_right fun hd ↦
            Set.disjoint_left.mp hd (hrp_ss.1 hxr) hxq
        rcases eq_or_lt_of_le (show p.1 ≤ q.1 by omega) with heq_k | hlt_k
        · have heq : q = p := by
            have hm : p.2 = q.2 := by
              by_contra hne
              exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne)
                (hrp_ss.1 hxr) (heq_k ▸ hpq_sub (hrp_ss.1 hxr))
            exact Prod.ext heq_k.symm hm.symm
          exact Finset.mem_insert.mpr (Or.inl heq)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨hqN, (dyadicCube_ssubset_iff_lt' hpq_sub).mpr hlt_k, hqs⟩))
      have hp_not_bad : absAvg g p ≤ 4 * absAvg g s ∧
          strictSquareSum K M N g s p ≤ (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 := by
        rcases eq_or_lt_of_le (dyadicCube_le_of_subset' hps_sub) with heq_k | hlt_k
        · have heq : p = s := by
            obtain ⟨z, hz⟩ := TauCeti.dyadicCube_nonempty p.1 p.2
            have hzs : z ∈ TauCeti.dyadicCube p.1 s.2 := heq_k ▸ hps_sub hz
            have hm : p.2 = s.2 := by
              by_contra hne
              exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hz hzs
            exact Prod.ext heq_k hm
          rw [heq, strictSquareSum_self]
          exact ⟨by linarith [absAvg_nonneg g s], by positivity⟩
        · have hp_tree : p ∈ treeCubes K M (N + 1) :=
            (mem_treeCubes_iff K M (N + 1)).mpr ⟨by omega, hps_sub.trans hs_sub⟩
          have hnot_bad : ¬ isBadSubcube K M N g s p := fun hbp ↦ by
            have heq := hmax_r p hbp hrp_ss.1
            have : p.1 = r.1 := congrArg Prod.fst heq
            omega
          unfold isBadSubcube at hnot_bad
          push Not at hnot_bad
          exact hnot_bad hp_tree ((dyadicCube_ssubset_iff_lt' hps_sub).mpr hlt_k)
      have hdiff_p : (dyadicDiff p.1 p.2 g x) ^ 2 ≤ 64 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by
        have hxch : x ∈ dyadicChildCube p.1 p.2 ε := hchild_eq ▸ hxr
        rw [dyadicDiff_of_mem_child hxch, ← hchild_eq, ← sq_abs]
        have habs_le : |(⨍ y in TauCeti.dyadicCube r.1 r.2, g y ∂volume) -
            (⨍ y in TauCeti.dyadicCube p.1 p.2, g y ∂volume)| ≤
            8 * (2 : ℝ) ^ d * absAvg g s := by
          have htri : |(⨍ y in TauCeti.dyadicCube r.1 r.2, g y ∂volume) -
              (⨍ y in TauCeti.dyadicCube p.1 p.2, g y ∂volume)| ≤
              absAvg g r + absAvg g p :=
            (abs_sub _ _).trans
              (add_le_add (abs_setAverage_le_absAvg (g := g) (s := r))
                (abs_setAverage_le_absAvg (g := g) (s := p)))
          have hr_le := absAvg_le_two_pow_mul_parent hg hs_sub hss_r
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two
          nlinarith [hp_not_bad.1, absAvg_nonneg g p, absAvg_nonneg g s]
        calc |(⨍ y in TauCeti.dyadicCube r.1 r.2, g y ∂volume) -
              (⨍ y in TauCeti.dyadicCube p.1 p.2, g y ∂volume)| ^ 2
            ≤ (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          _ = 64 * ((2 : ℝ) ^ 2) ^ d * (absAvg g s) ^ 2 := by rw [pow_right_comm]; ring
          _ = 64 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by norm_num
      have hQp_eq : ∑ q ∈ Qp, (dyadicDiff q.1 q.2 g x) ^ 2 = strictSquareSum K M N g s p := by
        rw [strictSquareSum_eq_filter]
        exact Finset.sum_congr rfl fun q hq ↦ by
          rw [dyadicDiff_eq_on_ssubset (Finset.mem_filter.mp hq).2.1 g (hrp_ss.1 hxr)]
      have hsum_filt : ∑ q ∈ stoppingRegime K M N g s, (dyadicDiff q.1 q.2 g x) ^ 2 =
          ∑ q ∈ (stoppingRegime K M N g s).filter (fun q ↦ x ∈ TauCeti.dyadicCube q.1 q.2),
            (dyadicDiff q.1 q.2 g x) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with hxq
        · rfl
        · simp [dyadicDiff_of_notMem hxq]
      have hinsert_le : ∑ q ∈ insert p Qp, (dyadicDiff q.1 q.2 g x) ^ 2 ≤
          (dyadicDiff p.1 p.2 g x) ^ 2 + ∑ q ∈ Qp, (dyadicDiff q.1 q.2 g x) ^ 2 := by
        by_cases hpQp : p ∈ Qp
        · rw [Finset.insert_eq_of_mem hpQp]
          linarith [sq_nonneg (dyadicDiff p.1 p.2 g x)]
        · rw [Finset.sum_insert hpQp]
      rw [hsum_filt]
      calc ∑ q ∈ (stoppingRegime K M N g s).filter (fun q ↦ x ∈ TauCeti.dyadicCube q.1 q.2),
              (dyadicDiff q.1 q.2 g x) ^ 2
          ≤ ∑ q ∈ insert p Qp, (dyadicDiff q.1 q.2 g x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_reg fun _ _ _ ↦ sq_nonneg _
        _ ≤ (dyadicDiff p.1 p.2 g x) ^ 2 + ∑ q ∈ Qp, (dyadicDiff q.1 q.2 g x) ^ 2 := hinsert_le
        _ = (dyadicDiff p.1 p.2 g x) ^ 2 + strictSquareSum K M N g s p := by rw [hQp_eq]
        _ ≤ 64 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 + (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 :=
            add_le_add hdiff_p hp_not_bad.2
        _ = 128 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by
            have : (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 = 64 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by
              calc (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2
                  = 64 * ((2 : ℝ) ^ 2) ^ d * (absAvg g s) ^ 2 := by rw [pow_right_comm]; ring
                _ = 64 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by norm_num
            linarith
    · push Not at hxr_ex
      let k₀ := K - ((N + 1 : ℕ) : ℤ)
      let l : ℤ × (Fin d → ℤ) := (k₀, TauCeti.dyadicIndex k₀ x)
      have hl1 : l.1 = K - ((N + 1 : ℕ) : ℤ) := rfl
      have hxl : x ∈ TauCeti.dyadicCube l.1 l.2 := TauCeti.mem_dyadicCube_dyadicIndex k₀ x
      have hls : TauCeti.dyadicCube l.1 l.2 ⊆ TauCeti.dyadicCube s.1 s.2 :=
        (TauCeti.dyadicCube_subset_or_disjoint (by omega) l.2 s.2).resolve_right fun hd ↦
          Set.disjoint_left.mp hd hxl hxs
      have hl_not_sq : strictSquareSum K M N g s l ≤ (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 := by
        rcases eq_or_lt_of_le (dyadicCube_le_of_subset' hls) with heq_k | hlt_k
        · have heq : l = s := by
            obtain ⟨z, hz⟩ := TauCeti.dyadicCube_nonempty l.1 l.2
            have hzs : z ∈ TauCeti.dyadicCube l.1 s.2 := heq_k ▸ hls hz
            have hm : l.2 = s.2 := by
              by_contra hne
              exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hz hzs
            exact Prod.ext heq_k hm
          rw [heq, strictSquareSum_self]; positivity
        · by_contra hgt
          push Not at hgt
          have hl_tree : l ∈ treeCubes K M (N + 1) :=
            (mem_treeCubes_iff K M (N + 1)).mpr ⟨le_rfl, hls.trans hs_sub⟩
          have hl_bad : isBadSubcube K M N g s l :=
            ⟨hl_tree, (dyadicCube_ssubset_iff_lt' hls).mpr hlt_k, Or.inr hgt⟩
          have hl_in : l ∈ (treeCubes K M (N + 1)).filter (isBadSubcube K M N g s) :=
            Finset.mem_filter.mpr ⟨hl_tree, hl_bad⟩
          obtain ⟨r, hr_in, hlr, hrmax⟩ := exists_maximal_cube_in_finset hl_in
          have hr_stop : r ∈ stoppingChildren K M N g s :=
            mem_stoppingChildren_iff.mpr ⟨(Finset.mem_filter.mp hr_in).2, fun r' hb' hsub' ↦
              hrmax r' (Finset.mem_filter.mpr ⟨hb'.1, hb'⟩) hsub'⟩
          exact hxr_ex r hr_stop (hlr hxl)
      let Ql := (treeCubes K M N).filter fun q ↦
        TauCeti.dyadicCube l.1 l.2 ⊂ TauCeti.dyadicCube q.1 q.2 ∧
          TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2
      have hsub_Ql : (stoppingRegime K M N g s).filter
          (fun q ↦ x ∈ TauCeti.dyadicCube q.1 q.2) ⊆ Ql := by
        intro q hq
        obtain ⟨hq_reg, hxq⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqN, hqs, -⟩ := mem_stoppingRegime_iff.mp hq_reg
        have hq_lo := ((mem_treeCubes_iff K M N).mp hqN).1
        have hlq_sub : TauCeti.dyadicCube l.1 l.2 ⊆ TauCeti.dyadicCube q.1 q.2 :=
          (TauCeti.dyadicCube_subset_or_disjoint (by omega) l.2 q.2).resolve_right fun hd ↦
            Set.disjoint_left.mp hd hxl hxq
        exact Finset.mem_filter.mpr
          ⟨hqN, (dyadicCube_ssubset_iff_lt' hlq_sub).mpr (by omega), hqs⟩
      have hsum_filt : ∑ q ∈ stoppingRegime K M N g s, (dyadicDiff q.1 q.2 g x) ^ 2 =
          ∑ q ∈ (stoppingRegime K M N g s).filter (fun q ↦ x ∈ TauCeti.dyadicCube q.1 q.2),
            (dyadicDiff q.1 q.2 g x) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with hxq
        · rfl
        · simp [dyadicDiff_of_notMem hxq]
      have hQl_eq : ∑ q ∈ Ql, (dyadicDiff q.1 q.2 g x) ^ 2 = strictSquareSum K M N g s l := by
        rw [strictSquareSum_eq_filter]
        exact Finset.sum_congr rfl fun q hq ↦ by
          rw [dyadicDiff_eq_on_ssubset (Finset.mem_filter.mp hq).2.1 g hxl]
      rw [hsum_filt]
      calc ∑ q ∈ (stoppingRegime K M N g s).filter (fun q ↦ x ∈ TauCeti.dyadicCube q.1 q.2),
              (dyadicDiff q.1 q.2 g x) ^ 2
          ≤ ∑ q ∈ Ql, (dyadicDiff q.1 q.2 g x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Ql fun _ _ _ ↦ sq_nonneg _
        _ = strictSquareSum K M N g s l := hQl_eq
        _ ≤ (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2 := hl_not_sq
        _ = 64 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by
            calc (8 * (2 : ℝ) ^ d * absAvg g s) ^ 2
                = 64 * ((2 : ℝ) ^ 2) ^ d * (absAvg g s) ^ 2 := by rw [pow_right_comm]; ring
              _ = 64 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by norm_num
        _ ≤ 128 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by
            have : 0 ≤ (4 : ℝ) ^ d * (absAvg g s) ^ 2 := by positivity
            linarith
  · rw [Set.indicator_of_notMem hxs, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun q hq ↦ ?_)
    have hqs := (mem_stoppingRegime_iff.mp hq).2.1
    rw [dyadicDiff_of_notMem fun hxq ↦ hxs (hqs hxq), sq, mul_zero]

private noncomputable def stoppingGen (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) : ℕ → Finset (ℤ × (Fin d → ℤ))
  | 0 => {(K, M)}
  | k + 1 => (stoppingGen K M N g k).biUnion (stoppingChildren K M N g)

private lemma stoppingGen_subset_treeCubes [NeZero d] (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) :
    ∀ (k : ℕ) {s : ℤ × (Fin d → ℤ)},
      s ∈ stoppingGen K M N g k →
        s ∈ treeCubes K M (N + 1) ∧ s.1 ≤ K - (k : ℤ)
  | 0, s => by
      simp only [stoppingGen, Finset.mem_singleton, Nat.cast_zero, sub_zero]
      rintro rfl
      exact ⟨(mem_treeCubes_iff K M (N + 1)).mpr ⟨by omega, Subset.rfl⟩, le_rfl⟩
  | k + 1, s => by
      simp only [stoppingGen, Finset.mem_biUnion]
      rintro ⟨p, hp, hs⟩
      obtain ⟨_, hp_le⟩ := stoppingGen_subset_treeCubes K M N g k hp
      obtain ⟨⟨hs_tree, hsp_ss, -⟩, -⟩ := mem_stoppingChildren_iff.mp hs
      have hlt : s.1 < p.1 := (dyadicCube_ssubset_iff_lt' hsp_ss.1).mp hsp_ss
      exact ⟨hs_tree, by omega⟩

private lemma pairwiseDisjoint_stoppingGen [NeZero d] (K : ℤ) (M : Fin d → ℤ) (N : ℕ)
    (g : (Fin d → ℝ) → ℝ) :
    ∀ k : ℕ, (stoppingGen K M N g k : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
      (fun s ↦ TauCeti.dyadicCube s.1 s.2)
  | 0 => by simp [stoppingGen]
  | k + 1 => by
      intro s₁ hs₁ s₂ hs₂ hne
      obtain ⟨p₁, hp₁, hch₁⟩ := Finset.mem_biUnion.mp hs₁
      obtain ⟨p₂, hp₂, hch₂⟩ := Finset.mem_biUnion.mp hs₂
      by_cases hp : p₁ = p₂
      · subst hp
        exact pairwiseDisjoint_stoppingChildren K M N g p₁ hch₁ hch₂ hne
      · exact (pairwiseDisjoint_stoppingGen K M N g k hp₁ hp₂ hp).mono
          (mem_stoppingChildren_iff.mp hch₁).1.2.1.1
          (mem_stoppingChildren_iff.mp hch₂).1.2.1.1

private lemma subset_stoppingChild_of_ssubset_stoppingGen [NeZero d] (K : ℤ) (M : Fin d → ℤ)
    (N : ℕ) (g : (Fin d → ℝ) → ℝ) :
    ∀ {k₁ k₂ : ℕ} {s₁ s₂ : ℤ × (Fin d → ℤ)},
      s₁ ∈ stoppingGen K M N g k₁ → s₂ ∈ stoppingGen K M N g k₂ →
      TauCeti.dyadicCube s₁.1 s₁.2 ⊂ TauCeti.dyadicCube s₂.1 s₂.2 →
      ∃ r ∈ stoppingChildren K M N g s₂,
        TauCeti.dyadicCube s₁.1 s₁.2 ⊆ TauCeti.dyadicCube r.1 r.2
  | 0, k₂, s₁, s₂, hs₁, hs₂, hss => by
      have hs₁_eq : s₁ = (K, M) := Finset.mem_singleton.mp hs₁
      subst hs₁_eq
      have hsub := ((mem_treeCubes_iff K M (N + 1)).mp
        (stoppingGen_subset_treeCubes K M N g k₂ hs₂).1).2
      exact (hss.2 hsub).elim
  | k₁ + 1, k₂, s₁, s₂, hs₁, hs₂, hss => by
      obtain ⟨p₁, hp₁, hch₁⟩ := Finset.mem_biUnion.mp hs₁
      have hs₁_p₁ : TauCeti.dyadicCube s₁.1 s₁.2 ⊂ TauCeti.dyadicCube p₁.1 p₁.2 :=
        (mem_stoppingChildren_iff.mp hch₁).1.2.1
      obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty s₁.1 s₁.2
      by_cases hle : s₂.1 ≤ p₁.1
      · have hs₂_p₁ : TauCeti.dyadicCube s₂.1 s₂.2 ⊆ TauCeti.dyadicCube p₁.1 p₁.2 :=
          (TauCeti.dyadicCube_subset_or_disjoint hle s₂.2 p₁.2).resolve_right fun hd ↦
            Set.disjoint_left.mp hd (hss.1 hx) (hs₁_p₁.1 hx)
        rcases eq_or_lt_of_le hle with heq_k | hlt_k
        · have heq : s₂ = p₁ := by
            have hm : s₂.2 = p₁.2 := by
              by_contra hne
              exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne)
                (hss.1 hx) (heq_k ▸ hs₁_p₁.1 hx)
            exact Prod.ext heq_k hm
          exact ⟨s₁, heq ▸ hch₁, Subset.rfl⟩
        · obtain ⟨r, hr_ch, hs₂_r⟩ := subset_stoppingChild_of_ssubset_stoppingGen K M N g
            hs₂ hp₁ ((dyadicCube_ssubset_iff_lt' hs₂_p₁).mpr hlt_k)
          have hdisj := pairwiseDisjoint_stoppingChildren K M N g p₁ hch₁ hr_ch
          by_cases hsr : s₁ = r
          · subst hsr; exact (hss.2 hs₂_r).elim
          · exact (Set.disjoint_left.mp (hdisj hsr) hx (hs₂_r (hss.1 hx))).elim
      · have hp₁_s₂ : TauCeti.dyadicCube p₁.1 p₁.2 ⊆ TauCeti.dyadicCube s₂.1 s₂.2 :=
          (TauCeti.dyadicCube_subset_or_disjoint (by omega) p₁.2 s₂.2).resolve_right fun hd ↦
            Set.disjoint_left.mp hd (hs₁_p₁.1 hx) (hss.1 hx)
        obtain ⟨r, hr_ch, hp₁_r⟩ := subset_stoppingChild_of_ssubset_stoppingGen K M N g
          hp₁ hs₂ ((dyadicCube_ssubset_iff_lt' hp₁_s₂).mpr (by omega))
        exact ⟨r, hr_ch, hs₁_p₁.1.trans hp₁_r⟩
  termination_by k₁ k₂ _ _ _ _ _ => k₁ + k₂

/-- **Pointwise Sparse Domination of the Truncated Dyadic Square Function**: for every positive
dimension $d \ne 0$, every top dyadic cube $Q_{\mathrm{top}} = Q(K, M) \subset \mathbb{R}^d$,
every finite truncation depth $N \in \mathbb{N}$, and every function
$g : \mathbb{R}^d \to \mathbb{R}$ integrable on $Q_{\mathrm{top}}$, there exist a finite family
$\mathcal{S}$ of dyadic subcubes of $Q_{\mathrm{top}}$ and pairwise disjoint measurable subsets
$E(s) \subseteq Q(s)$ ($s \in \mathcal{S}$) with $|Q(s)| \le 2 |E(s)|$ such that for all
$x \in \mathbb{R}^d$ and every finite index set $F$ of dyadic subcubes of $Q_{\mathrm{top}}$ of
level $\ge K - N$,
$$\sum_{q \in F} (\Delta_{Q(q)} g(x))^2
  \le 128 \cdot 4^d \sum_{s \in \mathcal{S}}
    \left(\fint_{Q(s)} |g(y)| \, dy\right)^2 \mathbf{1}_{Q(s)}(x).$$ -/
theorem exists_sparse_domination_dyadicSquareFunction_cube [NeZero d] (K : ℤ) (M : Fin d → ℤ)
    (N : ℕ) {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (TauCeti.dyadicCube K M) volume) :
    ∃ (𝒮 : Finset (ℤ × (Fin d → ℤ))) (E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)),
      (∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M) ∧
      (∀ s ∈ 𝒮, MeasurableSet (E s)) ∧
      (∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2) ∧
      (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E ∧
      (∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s)) ∧
      ∀ (F : Finset (ℤ × (Fin d → ℤ))),
        (∀ q ∈ F, K - (N : ℤ) ≤ q.1 ∧ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube K M) →
        ∀ x : Fin d → ℝ,
          (∑ q ∈ F, (dyadicDiff q.1 q.2 g x) ^ 2) ≤
            128 * (4 : ℝ) ^ d * ∑ s ∈ 𝒮,
              (⨍ y in TauCeti.dyadicCube s.1 s.2, |g y| ∂volume) ^ 2 *
                (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  let 𝒮 : Finset (ℤ × (Fin d → ℤ)) := (Finset.range (N + 2)).biUnion (stoppingGen K M N g)
  let E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ) := fun s ↦
    TauCeti.dyadicCube s.1 s.2 \
      ⋃ r ∈ stoppingChildren K M N g s, TauCeti.dyadicCube r.1 r.2
  have h𝒮_tree : ∀ s ∈ 𝒮, s ∈ treeCubes K M (N + 1) := by
    intro s hs
    obtain ⟨k, -, hsk⟩ := Finset.mem_biUnion.mp hs
    exact (stoppingGen_subset_treeCubes K M N g k hsk).1
  have h𝒮_sub : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M :=
    fun s hs ↦ ((mem_treeCubes_iff K M (N + 1)).mp (h𝒮_tree s hs)).2
  have h𝒮_closed : ∀ s ∈ 𝒮, stoppingChildren K M N g s ⊆ 𝒮 := by
    intro s hs r hr
    obtain ⟨k, hk_lt, hsk⟩ := Finset.mem_biUnion.mp hs
    rw [Finset.mem_range] at hk_lt
    obtain ⟨_, hsk_le⟩ := stoppingGen_subset_treeCubes K M N g k hsk
    obtain ⟨⟨hr_tree, hrs_ss, -⟩, -⟩ := mem_stoppingChildren_iff.mp hr
    have hr_lo := ((mem_treeCubes_iff K M (N + 1)).mp hr_tree).1
    have hr_lt : r.1 < s.1 := (dyadicCube_ssubset_iff_lt' hrs_ss.1).mp hrs_ss
    have hk1 : k + 1 < N + 2 := by omega
    exact Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_range.mpr hk1,
      Finset.mem_biUnion.mpr ⟨s, hsk, hr⟩⟩
  have hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s) := fun s _ ↦
    (TauCeti.measurableSet_dyadicCube s.1 s.2).diff
      (MeasurableSet.biUnion (Finset.countable_toSet _)
        fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2)
  have hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2 := fun _ _ ↦ Set.sdiff_subset
  have hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E := by
    intro s₁ hs₁ s₂ hs₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨k₁, -, hsk₁⟩ := Finset.mem_biUnion.mp hs₁
    obtain ⟨k₂, -, hsk₂⟩ := Finset.mem_biUnion.mp hs₂
    have hxs₁ := hx₁.1
    have hxs₂ := hx₂.1
    by_cases hle : s₁.1 ≤ s₂.1
    · have hsub : TauCeti.dyadicCube s₁.1 s₁.2 ⊆ TauCeti.dyadicCube s₂.1 s₂.2 :=
        (TauCeti.dyadicCube_subset_or_disjoint hle s₁.2 s₂.2).resolve_right fun hd ↦
          Set.disjoint_left.mp hd hxs₁ hxs₂
      rcases eq_or_lt_of_le hle with heq_k | hlt_k
      · have hm : s₁.2 = s₂.2 := by
          by_contra hm_ne
          exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hm_ne)
            hxs₁ (heq_k ▸ hxs₂)
        exact hne (Prod.ext heq_k hm)
      · obtain ⟨r, hr_ch, hs₁_r⟩ := subset_stoppingChild_of_ssubset_stoppingGen K M N g hsk₁ hsk₂
          ((dyadicCube_ssubset_iff_lt' hsub).mpr hlt_k)
        exact hx₂.2 (Set.mem_iUnion₂.mpr ⟨r, hr_ch, hs₁_r hxs₁⟩)
    · have hsub : TauCeti.dyadicCube s₂.1 s₂.2 ⊆ TauCeti.dyadicCube s₁.1 s₁.2 :=
        (TauCeti.dyadicCube_subset_or_disjoint (by omega) s₂.2 s₁.2).resolve_right fun hd ↦
          Set.disjoint_left.mp hd hxs₂ hxs₁
      obtain ⟨r, hr_ch, hs₂_r⟩ := subset_stoppingChild_of_ssubset_stoppingGen K M N g hsk₂ hsk₁
        ((dyadicCube_ssubset_iff_lt' hsub).mpr (by omega))
      exact hx₁.2 (Set.mem_iUnion₂.mpr ⟨r, hr_ch, hs₂_r hxs₂⟩)
  have hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s) := by
    intro s hs
    have hsum_le := sum_volume_real_stoppingChildren_le_half hg (h𝒮_tree s hs)
    let U := ⋃ r ∈ stoppingChildren K M N g s, TauCeti.dyadicCube r.1 r.2
    have hU_sub : U ⊆ TauCeti.dyadicCube s.1 s.2 :=
      Set.iUnion₂_subset fun r hr ↦ (mem_stoppingChildren_iff.mp hr).1.2.1.1
    have hU_meas : MeasurableSet U := MeasurableSet.biUnion (Finset.countable_toSet _)
      fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2
    have hU_real : volume.real U =
        ∑ r ∈ stoppingChildren K M N g s, volume.real (TauCeti.dyadicCube r.1 r.2) :=
      measureReal_biUnion_finset (pairwiseDisjoint_stoppingChildren K M N g s)
        (fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2)
        (fun r _ ↦ TauCeti.volume_dyadicCube_ne_top r.1 r.2)
    have hE_real : volume.real (E s) = volume.real (TauCeti.dyadicCube s.1 s.2) - volume.real U :=
      measureReal_sdiff hU_sub hU_meas (TauCeti.volume_dyadicCube_ne_top s.1 s.2)
    have hreal_ineq : volume.real (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume.real (E s) := by
      linarith
    have hE_fin : volume (E s) ≠ ⊤ :=
      ((measure_mono (hE_sub s hs)).trans_lt (TauCeti.volume_dyadicCube_ne_top s.1 s.2).lt_top).ne
    rw [← ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top s.1 s.2),
      ← ENNReal.ofReal_toReal hE_fin, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal hreal_ineq
  have hroot_mem : (K, M) ∈ 𝒮 :=
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), Finset.mem_singleton_self _⟩
  have hcov_tree : treeCubes K M N ⊆ 𝒮.biUnion (stoppingRegime K M N g) := by
    intro q hq
    obtain ⟨_, hq_sub⟩ := (mem_treeCubes_iff K M N).mp hq
    let Anc := 𝒮.filter fun s ↦ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube s.1 s.2
    have hAnc_ne : Anc.Nonempty := ⟨(K, M), Finset.mem_filter.mpr ⟨hroot_mem, hq_sub⟩⟩
    obtain ⟨s, hsAnc, hs_min⟩ := Anc.exists_minimalFor Prod.fst hAnc_ne
    obtain ⟨hs𝒮, hqs⟩ := Finset.mem_filter.mp hsAnc
    refine Finset.mem_biUnion.mpr ⟨s, hs𝒮, ?_⟩
    refine mem_stoppingRegime_iff.mpr ⟨hq, hqs, fun r hr hqr ↦ ?_⟩
    have hrAnc : r ∈ Anc := Finset.mem_filter.mpr ⟨h𝒮_closed s hs𝒮 hr, hqr⟩
    have hrs_ss := (mem_stoppingChildren_iff.mp hr).1.2.1
    have hr_lt : r.1 < s.1 := (dyadicCube_ssubset_iff_lt' hrs_ss.1).mp hrs_ss
    have hs_le : s.1 ≤ r.1 := hs_min hrAnc hr_lt.le
    omega
  refine ⟨𝒮, E, h𝒮_sub, hE_meas, hE_sub, hE_disj, hE_sparse, fun F hF x ↦ ?_⟩
  have hF_sub : F ⊆ treeCubes K M N := fun q hq ↦
    (mem_treeCubes_iff K M N).mpr (hF q hq)
  calc ∑ q ∈ F, (dyadicDiff q.1 q.2 g x) ^ 2
      ≤ ∑ q ∈ treeCubes K M N, (dyadicDiff q.1 q.2 g x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ q ∈ 𝒮.biUnion (stoppingRegime K M N g), (dyadicDiff q.1 q.2 g x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov_tree fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ s ∈ 𝒮, ∑ q ∈ stoppingRegime K M N g s, (dyadicDiff q.1 q.2 g x) ^ 2 :=
        sum_biUnion_le_of_nonneg _ _ fun _ ↦ sq_nonneg _
    _ ≤ ∑ s ∈ 𝒮, 128 * (4 : ℝ) ^ d * (absAvg g s) ^ 2 *
          (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ)) x :=
        Finset.sum_le_sum fun s hs ↦ sum_sq_stoppingRegime_le hg (h𝒮_tree s hs) x
    _ = 128 * (4 : ℝ) ^ d * ∑ s ∈ 𝒮,
          (⨍ y in TauCeti.dyadicCube s.1 s.2, |g y| ∂volume) ^ 2 *
            (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [absAvg]; ring

end SparseDominationCube

end MeasureTheory
