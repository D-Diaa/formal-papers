module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.ZMod

import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Canonical Model Elementary Abelian Lie Groups

This module defines the small signature `SchwartzBruhat.ElementaryLieSignature` indexing canonical
elementary abelian Lie groups
$$\mathbb{R}^m \times (\mathbb{R}/\mathbb{Z})^n \times \mathbb{Z}^r \times
  \prod_{i < \ell} (\mathbb{Z}/(d_i + 2)\mathbb{Z}),$$
implemented on Mathlib's `EuclideanSpace ℝ (Fin m)`, `UnitAddTorus (Fin n)`, `Fin r → ℤ`, and
`∀ i, ZMod (d i + 2)` (`SchwartzBruhat.ElementaryAbelianGroup`), together with their universal
connected-component cover, polynomial growth weight, no-small-subgroups neighborhood, compact
generation, and locally injective torus projection.

## Main declarations

- `SchwartzBruhat.ElementaryLieSignature`, `SchwartzBruhat.TorsionFactor`,
  `SchwartzBruhat.DiscreteFactor`, `SchwartzBruhat.ConnectedCover`,
  `SchwartzBruhat.ElementaryAbelianGroup`: signature and canonical model elementary abelian Lie
  group carrier.
- `SchwartzBruhat.coverSlice`, `SchwartzBruhat.coverProj`, `SchwartzBruhat.polyScale`: universal
  covering slices on the connected component and polynomial scale $\|x\| + \|z\|$.
- `SchwartzBruhat.exists_open_nhds_zero_trivial_subgroup`: no-small-subgroups property of
  `ElementaryAbelianGroup sig`.
- `SchwartzBruhat.exists_compact_closure_eq_top`: compact generation of
  `ElementaryAbelianGroup sig`.
- `SchwartzBruhat.toUnitAddTorus`, `SchwartzBruhat.exists_open_nhds_ker_toUnitAddTorus_eq_zero`:
  continuous homomorphism to `UnitAddTorus` with locally trivial kernel.

## Source correspondence

- Section D.1.9 (elementary abelian Lie group decompositions supporting Lemma D.1.9.1 and
  Proposition D.1.9.2).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace SchwartzBruhat

/-- Combinatorial signature $(m, n, r, (d_i)_{i < \ell})$ parameterizing the canonical model
elementary abelian Lie group
$\mathbb{R}^m \times \mathbb{T}^n \times \mathbb{Z}^r \times \prod_{i < \ell} \mathbb{Z}/(d_i+2)$.
Storing invariant moduli shifted by $2$ guarantees every cyclic factor is nontrivial and keeps the
parameter type in `Type`. -/
@[ext]
structure ElementaryLieSignature : Type where
  /-- Dimension $m$ of the Euclidean factor $\mathbb{R}^m$. -/
  realDim : ℕ
  /-- Dimension $n$ of the compact torus factor $(\mathbb{R}/\mathbb{Z})^n$. -/
  torusDim : ℕ
  /-- Rank $r$ of the discrete free abelian factor $\mathbb{Z}^r$. -/
  freeRank : ℕ
  /-- Number $\ell$ of finite cyclic factors. -/
  torsionLen : ℕ
  /-- Shifted moduli $d_i$ representing cyclic factors $\mathbb{Z}/(d_i + 2)\mathbb{Z}$. -/
  torsionMod : Fin torsionLen → ℕ

namespace ElementaryLieSignature

/-- Signature of the pure Euclidean group $\mathbb{R}^m$. -/
def euclidean (m : ℕ) : ElementaryLieSignature where
  realDim := m
  torusDim := 0
  freeRank := 0
  torsionLen := 0
  torsionMod := Fin.elim0

/-- Definitional unfolding of `ElementaryLieSignature.euclidean`. -/
theorem euclidean_def (m : ℕ) :
    euclidean m = ⟨m, 0, 0, 0, Fin.elim0⟩ := rfl

@[simp, grind =]
theorem realDim_euclidean (m : ℕ) : (euclidean m).realDim = m := rfl

@[simp, grind =]
theorem torusDim_euclidean (m : ℕ) : (euclidean m).torusDim = 0 := rfl

@[simp, grind =]
theorem freeRank_euclidean (m : ℕ) : (euclidean m).freeRank = 0 := rfl

@[simp, grind =]
theorem torsionLen_euclidean (m : ℕ) : (euclidean m).torsionLen = 0 := rfl

/-- Signature of the pure compact torus $(\mathbb{R}/\mathbb{Z})^n$. -/
def torus (n : ℕ) : ElementaryLieSignature where
  realDim := 0
  torusDim := n
  freeRank := 0
  torsionLen := 0
  torsionMod := Fin.elim0

/-- Signature of the pure discrete lattice $\mathbb{Z}^r$. -/
def lattice (r : ℕ) : ElementaryLieSignature where
  realDim := 0
  torusDim := 0
  freeRank := r
  torsionLen := 0
  torsionMod := Fin.elim0

/-- Signature of the trivial one-element elementary abelian Lie group. -/
def zero : ElementaryLieSignature := euclidean 0

end ElementaryLieSignature

/-- Finite discrete torsion factor $\prod_{i < \ell} \mathbb{Z}/(d_i + 2)\mathbb{Z}$ associated to
`sig : ElementaryLieSignature`. -/
abbrev TorsionFactor (sig : ElementaryLieSignature) : Type :=
  ∀ i : Fin sig.torsionLen, ZMod (sig.torsionMod i + 2)

/-- Discrete finitely generated abelian factor $\mathbb{Z}^r \times F$ associated to
`sig : ElementaryLieSignature`. -/
abbrev DiscreteFactor (sig : ElementaryLieSignature) : Type :=
  (Fin sig.freeRank → ℤ) × TorsionFactor sig

/-- Euclidean universal cover $\mathbb{R}^m \times \mathbb{R}^n$ of the identity component of
`ElementaryAbelianGroup sig`. -/
abbrev ConnectedCover (sig : ElementaryLieSignature) : Type :=
  EuclideanSpace ℝ (Fin sig.realDim) × EuclideanSpace ℝ (Fin sig.torusDim)

/-- Canonical model elementary abelian Lie group
$\mathbb{R}^m \times (\mathbb{R}/\mathbb{Z})^n \times (\mathbb{Z}^r \times F)$. -/
abbrev ElementaryAbelianGroup (sig : ElementaryLieSignature) : Type :=
  EuclideanSpace ℝ (Fin sig.realDim) × UnitAddTorus (Fin sig.torusDim) × DiscreteFactor sig

/-- Lift map sending a point `w = (x, y)` of `ConnectedCover sig` and a discrete index
`d : DiscreteFactor sig` to the corresponding element of `ElementaryAbelianGroup sig`. -/
def coverSlice (sig : ElementaryLieSignature) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) : ElementaryAbelianGroup sig :=
  (w.1, fun i ↦ (w.2 i : UnitAddCircle), d)

/-- Definitional unfolding of `coverSlice`. -/
theorem coverSlice_def (sig : ElementaryLieSignature) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) :
    coverSlice sig d w = (w.1, fun i ↦ (w.2 i : UnitAddCircle), d) := rfl

@[simp, grind =]
theorem coverSlice_fst (sig : ElementaryLieSignature) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) :
    (coverSlice sig d w).1 = w.1 := rfl

@[simp, grind =]
theorem coverSlice_snd_fst (sig : ElementaryLieSignature) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) (i : Fin sig.torusDim) :
    (coverSlice sig d w).2.1 i = (w.2 i : UnitAddCircle) := rfl

@[simp, grind =]
theorem coverSlice_snd_snd (sig : ElementaryLieSignature) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) :
    (coverSlice sig d w).2.2 = d := rfl

/-- Continuous covering homomorphism from `ConnectedCover sig` into the identity component of
`ElementaryAbelianGroup sig`. -/
def coverProj (sig : ElementaryLieSignature) :
    ConnectedCover sig →ₜ+ ElementaryAbelianGroup sig where
  toFun := coverSlice sig 0
  map_zero' := by ext <;> simp [coverSlice]
  map_add' u v := by ext <;> simp [coverSlice]
  continuous_toFun := by
    refine Continuous.prodMk continuous_fst (Continuous.prodMk ?_ continuous_const)
    exact continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((EuclideanSpace.proj i).continuous.comp continuous_snd)

@[simp, grind =]
theorem coverProj_apply (sig : ElementaryLieSignature) (w : ConnectedCover sig) :
    coverProj sig w = coverSlice sig 0 w := rfl

/-- Every `coverSlice` decomposes as `coverProj` plus a discrete basepoint. -/
theorem coverSlice_eq_coverProj_add (sig : ElementaryLieSignature) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) :
    coverSlice sig d w = coverProj sig w + (0, 0, d) := by
  ext <;> simp [coverSlice]

/-- Polynomial growth scale $\|x\| + \|z\|$ of an element $(x, t, (z, f))$ of
`ElementaryAbelianGroup sig`. -/
def polyScale {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig) : ℝ :=
  ‖a.1‖ + ‖a.2.2.1‖

/-- Definitional unfolding of `polyScale`. -/
theorem polyScale_def {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig) :
    polyScale a = ‖a.1‖ + ‖a.2.2.1‖ := rfl

@[simp, grind =]
theorem polyScale_zero (sig : ElementaryLieSignature) :
    polyScale (0 : ElementaryAbelianGroup sig) = 0 := by
  simp [polyScale]

/-- The polynomial scale `polyScale a` is nonnegative. -/
theorem polyScale_nonneg {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig) :
    0 ≤ polyScale a := by
  dsimp only [polyScale]; positivity

@[simp, grind =]
theorem polyScale_neg {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig) :
    polyScale (-a) = polyScale a := by
  simp [polyScale]

/-- Subadditivity of `polyScale` under addition. -/
theorem polyScale_add_le {sig : ElementaryLieSignature} (a b : ElementaryAbelianGroup sig) :
    polyScale (a + b) ≤ polyScale a + polyScale b := by
  dsimp only [polyScale, Prod.fst_add, Prod.snd_add]
  linarith [norm_add_le a.1 b.1, norm_add_le a.2.2.1 b.2.2.1]

/-- Subadditivity of `polyScale` under subtraction. -/
theorem polyScale_sub_le {sig : ElementaryLieSignature} (a b : ElementaryAbelianGroup sig) :
    polyScale (a - b) ≤ polyScale a + polyScale b := by
  simpa [sub_eq_add_neg] using polyScale_add_le a (-b)

@[simp, grind =]
theorem polyScale_coverSlice (sig : ElementaryLieSignature) (d : DiscreteFactor sig)
    (w : ConnectedCover sig) :
    polyScale (coverSlice sig d w) = ‖w.1‖ + ‖d.1‖ := rfl

/-- Continuous additive homomorphism projecting `ElementaryAbelianGroup sig` to
`UnitAddTorus (Fin (sig.realDim + sig.torusDim))` by reducing the Euclidean coordinates modulo $1$
and retaining the torus coordinates. -/
def toUnitAddTorus (sig : ElementaryLieSignature) :
    ElementaryAbelianGroup sig →ₜ+ UnitAddTorus (Fin (sig.realDim + sig.torusDim)) where
  toFun a k :=
    (finSumFinEquiv.symm k).elim (fun i ↦ (a.1 i : UnitAddCircle)) (fun j ↦ a.2.1 j)
  map_zero' := by
    ext k; obtain ⟨i | j, hk⟩ := finSumFinEquiv.surjective k <;> simp [← hk]
  map_add' a b := by
    ext k; obtain ⟨i | j, hk⟩ := finSumFinEquiv.surjective k <;> simp [← hk]
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    obtain ⟨i | j, hk⟩ := finSumFinEquiv.surjective k
    · subst hk
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((EuclideanSpace.proj i).continuous.comp continuous_fst)
    · subst hk
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)

@[simp, grind =]
theorem toUnitAddTorus_natAdd (sig : ElementaryLieSignature) (a : ElementaryAbelianGroup sig)
    (j : Fin sig.torusDim) :
    toUnitAddTorus sig a (Fin.natAdd sig.realDim j) = a.2.1 j := by
  change (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))).elim _ _ = _
  simp

@[simp, grind =]
theorem toUnitAddTorus_castAdd (sig : ElementaryLieSignature) (a : ElementaryAbelianGroup sig)
    (i : Fin sig.realDim) :
    toUnitAddTorus sig a (Fin.castAdd sig.torusDim i) = (a.1 i : UnitAddCircle) := by
  change (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))).elim _ _ = _
  simp

private lemma eq_zero_of_coe_unitAddCircle_eq_zero_of_abs_lt {r : ℝ} (habs : |r| < 1 / 2)
    (h0 : (r : UnitAddCircle) = 0) : r = 0 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0)
  rw [zsmul_one] at hk
  subst hk
  have hk_abs : |(k : ℝ)| < 1 := habs.trans (by norm_num)
  have hk0 : k = 0 := by exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
  simp [hk0]

/-- The kernel of `toUnitAddTorus sig` meets an open neighborhood of `0` only at `0`. -/
theorem exists_open_nhds_ker_toUnitAddTorus_eq_zero (sig : ElementaryLieSignature) :
    ∃ W : Set (ElementaryAbelianGroup sig),
      IsOpen W ∧ (0 : ElementaryAbelianGroup sig) ∈ W ∧
        ∀ a ∈ W, toUnitAddTorus sig a = 0 → a = 0 := by
  refine ⟨Metric.ball 0 (1 / 2) ×ˢ (Set.univ ×ˢ {(0 : DiscreteFactor sig)}),
    Metric.isOpen_ball.prod (isOpen_univ.prod (isOpen_discrete _)),
    ⟨Metric.mem_ball_self (by norm_num), trivial, rfl⟩, ?_⟩
  rintro ⟨x, t, d⟩ ⟨hx, -, hd : d = 0⟩ hker
  subst hd
  have hx0 : x = 0 := by
    ext i
    have hi : |x i| < 1 / 2 := by
      have hle : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      rw [Metric.mem_ball, dist_zero_right] at hx
      simpa [Real.norm_eq_abs] using hle.trans_lt hx
    exact eq_zero_of_coe_unitAddCircle_eq_zero_of_abs_lt hi
      (by simpa using congr_fun hker (Fin.castAdd sig.torusDim i))
  have ht0 : t = 0 := by
    ext j
    simpa using congr_fun hker (Fin.natAdd sig.realDim j)
  simp [hx0, ht0]

/-- **No-small-subgroups property** of `ElementaryAbelianGroup sig`: there exists an open
neighborhood $W$ of $0$ containing no nontrivial additive subgroup. -/
theorem exists_open_nhds_zero_trivial_subgroup (sig : ElementaryLieSignature) :
    ∃ W : Set (ElementaryAbelianGroup sig),
      IsOpen W ∧ (0 : ElementaryAbelianGroup sig) ∈ W ∧
        ∀ H : AddSubgroup (ElementaryAbelianGroup sig), (H : Set _) ⊆ W → H = ⊥ := by
  let arc : Set UnitAddCircle := QuotientAddGroup.mk '' Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)
  have harc_open : IsOpen arc := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have harc_zero : (0 : UnitAddCircle) ∈ arc := ⟨0, by norm_num, by simp⟩
  have harc_triv : ∀ u : UnitAddCircle, (∀ k : ℕ, k • u ∈ arc) → u = 0 := by
    intro u hu
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
    let δ : ℝ := r - round r
    have hδ_eq : (δ : UnitAddCircle) = (r : UnitAddCircle) := by
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      exact ⟨-round r, by simp [δ]⟩
    by_contra hne
    have hδ_ne : δ ≠ 0 := fun h0 ↦ hne (by rw [← hδ_eq, h0, QuotientAddGroup.mk_zero])
    have hδ_pos : 0 < |δ| := abs_pos.mpr hδ_ne
    have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round r
    let q : ℕ := ⌊(1 / 4 : ℝ) / |δ|⌋₊
    let k₀ : ℕ := q + 1
    have hk₀_gt : (1 / 4 : ℝ) < (k₀ : ℝ) * |δ| :=
      (div_lt_iff₀ hδ_pos).mp (by simpa [k₀, q] using Nat.lt_floor_add_one ((1 / 4 : ℝ) / |δ|))
    have hq_le : (q : ℝ) * |δ| ≤ 1 / 4 :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (by positivity))
    have hk₀_upper : (k₀ : ℝ) * |δ| ≤ 3 / 4 := by
      have hcast : (k₀ : ℝ) * |δ| = (q : ℝ) * |δ| + |δ| := by
        simp [k₀, add_mul]
      linarith
    obtain ⟨s, hs_mem, hs_eq⟩ := hu k₀
    have hnsmul : ((k₀ * δ : ℝ) : UnitAddCircle) = k₀ • (r : UnitAddCircle) := by
      rw [← hδ_eq, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem).mp (hs_eq.trans hnsmul.symm))
    rw [zsmul_one] at hm
    have hs_abs : |s| < 1 / 4 := abs_lt.mpr hs_mem
    have hm_zero : m = 0 := by
      by_contra hm0
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hrev : |(k₀ : ℝ) * δ + (m : ℝ)| = |s| := by congr 1; linarith
      have htri : |(m : ℝ)| - (k₀ : ℝ) * |δ| ≤ |(k₀ : ℝ) * δ + (m : ℝ)| := by
        have h2 : |(k₀ : ℝ) * δ| = (k₀ : ℝ) * |δ| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k₀)]
        have h3 := abs_sub_abs_le_abs_sub ((m : ℝ)) (-(k₀ : ℝ) * δ)
        simpa [abs_neg, h2, sub_neg_eq_add, add_comm] using h3
      linarith
    have hcontra : |(k₀ : ℝ) * δ| = |s| := by
      rw [hm_zero, Int.cast_zero] at hm
      have hsk : s = (k₀ : ℝ) * δ := by linarith
      rw [hsk]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k₀)] at hcontra
    linarith
  refine ⟨Metric.ball 0 1 ×ˢ ((Set.univ.pi fun _ ↦ arc) ×ˢ {(0 : DiscreteFactor sig)}),
    Metric.isOpen_ball.prod
      ((isOpen_set_pi Set.finite_univ fun _ _ ↦ harc_open).prod (isOpen_discrete _)),
    ⟨Metric.mem_ball_self zero_lt_one, fun _ _ ↦ harc_zero, rfl⟩, ?_⟩
  intro H hHW
  refine eq_bot_iff.mpr fun ⟨x, t, d⟩ hmem ↦ ?_
  have hd0 : d = 0 := (hHW hmem).2.2
  have hx0 : x = 0 := by
    by_contra hx_ne
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ‖x‖)
    have hkm : k • (x, t, d) ∈ H := H.nsmul_mem hmem k
    have hk_ball : ‖k • x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using (hHW hkm).1
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hk_ball
    linarith [(div_lt_iff₀ hx_pos).mp hk]
  have ht0 : t = 0 := by
    ext j
    refine harc_triv (t j) fun k ↦ ?_
    exact (hHW (H.nsmul_mem hmem k)).2.1 j (Set.mem_univ j)
  simp [hx0, ht0, hd0]

/-- **Compact generation** of `ElementaryAbelianGroup sig`: there exists a compact subset whose
additive subgroup closure is the whole group. -/
theorem exists_compact_closure_eq_top (sig : ElementaryLieSignature) :
    ∃ K : Set (ElementaryAbelianGroup sig),
      IsCompact K ∧ AddSubgroup.closure K = ⊤ := by
  classical
  let zGen : Set (Fin sig.freeRank → ℤ) :=
    {0} ∪ Set.range fun j : Fin sig.freeRank ↦ Pi.single j (1 : ℤ)
  let Dset : Set (DiscreteFactor sig) := zGen ×ˢ (Set.univ : Set (TorsionFactor sig))
  have hD_fin : Dset.Finite :=
    ((Set.finite_singleton 0).union (Set.finite_range _)).prod Set.finite_univ
  let K : Set (ElementaryAbelianGroup sig) :=
    Metric.closedBall 0 1 ×ˢ (Set.univ ×ˢ Dset)
  refine ⟨K, (ProperSpace.isCompact_closedBall 0 1).prod (isCompact_univ.prod hD_fin.isCompact),
    eq_top_iff.mpr ?_⟩
  rintro ⟨x, t, ⟨z, f⟩⟩ -
  have hx_mem : (x, (0 : UnitAddTorus (Fin sig.torusDim)), (0 : DiscreteFactor sig)) ∈
      AddSubgroup.closure K := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hN_pos : 0 < (N + 1 : ℝ) := by positivity
    let y : EuclideanSpace ℝ (Fin sig.realDim) := (N + 1 : ℝ)⁻¹ • x
    have hy_norm : ‖y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_le_iff₀ hN_pos]
      linarith
    have hy_K : (y, (0 : UnitAddTorus (Fin sig.torusDim)), (0 : DiscreteFactor sig)) ∈ K :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm, trivial,
        Or.inl rfl, trivial⟩
    have hsum : (N + 1) • (y, (0 : UnitAddTorus (Fin sig.torusDim)), (0 : DiscreteFactor sig)) =
        (x, 0, 0) := by
      ext i
      · change ((N + 1 : ℕ) • y) i = x i
        rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
        simp [y, smul_smul, hN_pos.ne']
      · simp
      · simp
      · simp
    exact hsum ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure hy_K) (N + 1)
  have ht_mem : ((0 : EuclideanSpace ℝ (Fin sig.realDim)), t, (0 : DiscreteFactor sig)) ∈
      AddSubgroup.closure K :=
    AddSubgroup.subset_closure
      ⟨Metric.mem_closedBall_self zero_le_one, trivial, Or.inl rfl, trivial⟩
  have hf_mem : ((0 : EuclideanSpace ℝ (Fin sig.realDim)),
      (0 : UnitAddTorus (Fin sig.torusDim)), ((0 : Fin sig.freeRank → ℤ), f)) ∈
      AddSubgroup.closure K :=
    AddSubgroup.subset_closure
      ⟨Metric.mem_closedBall_self zero_le_one, trivial, Or.inl rfl, trivial⟩
  have hz_mem : ((0 : EuclideanSpace ℝ (Fin sig.realDim)),
      (0 : UnitAddTorus (Fin sig.torusDim)), (z, (0 : TorsionFactor sig))) ∈
      AddSubgroup.closure K := by
    let inlZ : (Fin sig.freeRank → ℤ) →+ ElementaryAbelianGroup sig :=
      { toFun w := (0, 0, (w, 0))
        map_zero' := rfl
        map_add' _ _ := by ext <;> simp }
    have hz_eq : z = ∑ j : Fin sig.freeRank, z j • Pi.single j (1 : ℤ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hgen (j : Fin sig.freeRank) : inlZ (Pi.single j 1) ∈ K :=
      ⟨Metric.mem_closedBall_self zero_le_one, trivial, Or.inr ⟨j, rfl⟩, trivial⟩
    change inlZ z ∈ AddSubgroup.closure K
    rw [hz_eq, map_sum]
    exact AddSubgroup.sum_mem _ fun j _ ↦ by
      rw [map_zsmul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (hgen j)) (z j)
  have htotal := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hx_mem ht_mem)
    (AddSubgroup.add_mem _ hz_mem hf_mem)
  convert htotal using 1
  ext <;> simp

end SchwartzBruhat

end
