module

public import PaperLib.Dynamics.Circle.Rotation.Defs

import PaperLib.Dynamics.Circle.Rotation.BoundMaps
import PaperLib.Dynamics.Interval.Sharkovskii.FullForcing

/-!
# Misiurewicz's Characterization of Modified Rotation Sets

Characterization half of Misiurewicz's theorem describing the modified rotation set `mrpSet F` of
every continuous degree-one circle map lift `F : CircleDeg1Map` as the modified convex hull
`mrpConvexHull {p₁, p₂}` of two canonical endpoint pairs over the rotation interval
`[F.lowerBoundLift.translationNumber, F.upperBoundLift.translationNumber]`:
- Global Sharkovsky forcing (`PaperLib.Dynamics.exists_minimalPeriod_of_sharkovskiiLe`) on densely
  ordered conditionally complete linear orders without an a priori compact invariant interval, via
  clamping onto the convex hull of a periodic orbit.
- Reduction of rational lifted cycles `(m * n, m * k)` (`gcd(|k|, n) = 1`) and rational fibers of
  `PaperLib.Dynamics.mrpSet` to minimal periods of the rescaled degree-one map
  `(F ^ n).addConst (-k)`.
- Interior periodic forcing
  (`PaperLib.Dynamics.CircleDeg1Map.exists_minimalPeriod_of_translationNumber_neg_pos`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_isLiftedCycle_of_mem_Ioo_rotSet`): whenever
  `G.lowerBoundLift.translationNumber < 0 < G.upperBoundLift.translationNumber`, `G` realizes
  lifted cycles `(m, 0)` of every minimal period `m ≥ 1`.
- Sharkovsky downward closure of prong fibers, canonical prong-height extraction
  (`PaperLib.Dynamics.CircleDeg1Map.mrpProng`,
  `PaperLib.Dynamics.CircleDeg1Map.lowerMrpEndpoint`,
  `PaperLib.Dynamics.CircleDeg1Map.upperMrpEndpoint`), Misiurewicz's characterization theorem
  (`PaperLib.Dynamics.CircleDeg1Map.mrpSet_eq_mrpConvexHull`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_endpoints_mrpSet_eq_mrpConvexHull`), and concrete
  witnesses (`PaperLib.Dynamics.CircleDeg1Map.mrpSet_translate_rat`,
  `PaperLib.Dynamics.CircleDeg1Map.mrpSet_sineLift_one`).

## Main definitions

- `PaperLib.Dynamics.CircleDeg1Map.mrpProng`: canonical Sharkovsky prong height above each real
  rotation number (totalized to `.zero` outside `rotSet F`).
- `PaperLib.Dynamics.CircleDeg1Map.lowerMrpEndpoint`,
  `PaperLib.Dynamics.CircleDeg1Map.upperMrpEndpoint`: canonical lower and upper modified rotation
  endpoint pairs of `F`.

## Main results

- `PaperLib.Dynamics.exists_minimalPeriod_of_sharkovskiiLe`: global Sharkovsky forcing for
  continuous self-maps without an ambient invariant interval hypothesis.
- `PaperLib.Dynamics.CircleDeg1Map.isLiftedCycle_zero_iff_minimalPeriod`,
  `PaperLib.Dynamics.CircleDeg1Map.isLiftedCycle_mul_iff_minimalPeriod`,
  `PaperLib.Dynamics.CircleDeg1Map.mem_mrpSet_fin_rat_iff`: reduction of rational lifted cycles to
  minimal periods of `(F ^ n).addConst (-k)`.
- `PaperLib.Dynamics.CircleDeg1Map.exists_minimalPeriod_of_translationNumber_neg_pos`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_isLiftedCycle_zero_of_translationNumber_neg_pos`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_isLiftedCycle_of_mem_Ioo_rotSet`,
  `PaperLib.Dynamics.CircleDeg1Map.mem_mrpSet_of_mem_Ioo_rotSet`: interior full-period forcing.
- `PaperLib.Dynamics.ModifiedRotProng.existsUnique_memTail_iff`,
  `PaperLib.Dynamics.CircleDeg1Map.mem_mrpSet_of_memTail`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_isLiftedCycle_of_mem_rotSet`,
  `PaperLib.Dynamics.CircleDeg1Map.existsUnique_mrpProng_of_mem_rotSet`,
  `PaperLib.Dynamics.CircleDeg1Map.mem_mrpSet_iff_memTail_mrpProng`: Sharkovsky prong-tail
  classification and canonical endpoint pairs.
- `PaperLib.Dynamics.CircleDeg1Map.mrpSet_eq_mrpConvexHull`,
  `PaperLib.Dynamics.CircleDeg1Map.mrpConvexHull_mrpSet`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_endpoints_mrpSet_eq_mrpConvexHull`: Misiurewicz's
  characterization of modified rotation sets.
- `PaperLib.Dynamics.CircleDeg1Map.mrpSet_translate_rat`,
  `PaperLib.Dynamics.CircleDeg1Map.mrpSet_sineLift_one`: concrete rational-translation and
  sine-lift witnesses.

## References

- L. Alsedà, J. Llibre, and M. Misiurewicz, *Combinatorial Dynamics and Entropy in Dimension One*,
  2nd ed., Advanced Series in Nonlinear Dynamics 5, World Scientific, 2000, doi:10.1142/4205.
- M. Misiurewicz, *Rotation intervals for a class of maps of the real line into itself*, Ergodic
  Theory Dynam. Systems 6 (1986), 117–132, doi:10.1017/s0143385700003321.

## Tags

circle map, degree-one lift, modified rotation set, Misiurewicz theorem, Sharkovsky forcing,
lifted cycle, periodic orbit
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics Filter Function Set
open scoped Topology

section GlobalSharkovskii

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

/-- **Global Sharkovsky's theorem**: if $\alpha$ is a densely ordered conditionally complete linear
order equipped with the order topology, $f : \alpha \to \alpha$ is continuous, $x_0 \in \alpha$ has
minimal period $m \ge 1$ under $f$, and $n \ge 1$ satisfies $m \preceq_{\mathrm{Sh}} n$, then there
exists $y \in \alpha$ of minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_sharkovskiiLe {f : α → α} {x₀ : α} {m n : ℕ}
    (hf : Continuous f) (hmp : minimalPeriod f x₀ = m) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hle : SharkovskiiLe m n) :
    ∃ y : α, minimalPeriod f y = n := by
  let O : Finset α := (Finset.range m).image (fun j ↦ f^[j] x₀)
  have hO_iter : ∀ k : ℕ, f^[k] x₀ ∈ O := fun k ↦
    Finset.mem_image.mpr ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k hm), by
      rw [← hmp, iterate_mod_minimalPeriod_eq]⟩
  have hOne : O.Nonempty := ⟨x₀, hO_iter 0⟩
  let a : α := O.min' hOne
  let b : α := O.max' hOne
  have hab : a ≤ b := (O.min'_le x₀ (hO_iter 0)).trans (O.le_max' x₀ (hO_iter 0))
  have hO_sub : ∀ z ∈ O, z ∈ Icc a b := fun z hz ↦ ⟨O.min'_le z hz, O.le_max' z hz⟩
  have hO_maps : ∀ z ∈ O, f z ∈ O := by
    intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    rw [← iterate_succ_apply' f j x₀]; exact hO_iter (j + 1)
  let g : α → α := fun x ↦ max a (min b (f x))
  have hg_cont : Continuous g := continuous_const.max (continuous_const.min hf)
  have hg_maps : MapsTo g (Icc a b) (Icc a b) := fun _ _ ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hg_eq_O : ∀ z ∈ O, g z = f z := fun z hz ↦ by
    have hfz := hO_sub _ (hO_maps z hz)
    dsimp [g]; rw [min_eq_right hfz.2, max_eq_right hfz.1]
  have hg_iter_O : ∀ z ∈ O, ∀ k : ℕ, g^[k] z = f^[k] z ∧ f^[k] z ∈ O := fun z hz k ↦ by
    induction k with
    | zero => exact ⟨rfl, hz⟩
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih.1, hg_eq_O _ ih.2]
      exact ⟨rfl, hO_maps _ ih.2⟩
  have hg_mp : minimalPeriod g x₀ = m := by
    rw [← hmp]; refine minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ ?_
    rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, (hg_iter_O x₀ (hO_iter 0) k).1]
  obtain ⟨y, -, hy_mp⟩ := exists_minimalPeriod_of_sharkovskiiLe_of_continuousOn
    hab hg_cont.continuousOn hg_maps (hO_sub x₀ (hO_iter 0)) hg_mp hm hn hle
  have hg_per_eq : ∀ z : α, g^[n] z = z → g z = f z := fun z hz_per ↦ by
    by_contra hne
    have hgz_O : g z ∈ O := by
      rcases lt_or_ge (f z) a with hfa | haf
      · have hmin : min b (f z) = f z := min_eq_right (hfa.le.trans hab)
        have hmax : g z = a := by dsimp [g]; rw [hmin, max_eq_left hfa.le]
        rw [hmax]; exact O.min'_mem hOne
      · rcases le_or_gt (f z) b with hfb | hbf
        · exact (hne (by dsimp [g]; rw [min_eq_right hfb, max_eq_right haf])).elim
        · have hmax : g z = b := by dsimp [g]; rw [min_eq_left hbf.le, max_eq_right hab]
          rw [hmax]; exact O.max'_mem hOne
    have hz_O : z ∈ O := by
      have hit := hg_iter_O (g z) hgz_O (n - 1)
      have heq : g^[n - 1] (g z) = z := by
        rw [← iterate_succ_apply g (n - 1) z, show (n - 1).succ = n by omega, hz_per]
      rw [← heq, hit.1]
      exact hit.2
    exact hne (hg_eq_O z hz_O)
  have hy_per_n : g^[n] y = y := by
    have h := iterate_minimalPeriod (f := g) (x := y); rwa [hy_mp] at h
  have hy_iter_eq : ∀ k : ℕ, f^[k] y = g^[k] y := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      refine (hg_per_eq (g^[k] y) ?_).symm
      rw [← iterate_add_apply, add_comm, iterate_add_apply, hy_per_n]
  refine ⟨y, ?_⟩
  rw [← hy_mp]; refine minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ ?_
  rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, hy_iter_eq k]

end GlobalSharkovskii

section LiftedCycleReductions

namespace CircleDeg1Map

private lemma iterate_add_int_eq (F : CircleDeg1Map) (r : ℕ) (x : ℝ) (k : ℤ) :
    F^[r] (x + k) = F^[r] x + k := by
  induction r with
  | zero => simp
  | succ s ih => simp [iterate_succ_apply', ih]

private lemma iterate_mul_eq_add (F : CircleDeg1Map) {x : ℝ} {q : ℕ} {p : ℤ}
    (hFq : F^[q] x = x + p) (m : ℕ) : F^[m * q] x = x + (m : ℝ) * (p : ℝ) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hcast : (r : ℝ) * (p : ℝ) = (((r : ℤ) * p : ℤ) : ℝ) := by push_cast; rfl
    rw [Nat.succ_mul, add_comm (r * q) q, iterate_add_apply, ih, hcast,
      F.iterate_add_int_eq q x ((r : ℤ) * p), hFq]
    push_cast; ring

private lemma iterate_pow_addConst (F : CircleDeg1Map) (n : ℕ) (k : ℤ) (m : ℕ) (x : ℝ) :
    ((F ^ n).addConst (-(k : ℝ)))^[m] x = F^[m * n] x - (m : ℝ) * (k : ℝ) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hcast : (r : ℝ) * (k : ℝ) = (((r : ℤ) * k : ℤ) : ℝ) := by push_cast; rfl
    rw [iterate_succ_apply', ih, hcast, addConst_apply, (F ^ n).map_sub_int, coe_pow,
      ← iterate_add_apply, show n + r * n = (r + 1) * n by rw [Nat.succ_mul, add_comm]]
    push_cast; ring

/-- For $n > 0$ with $\gcd(|k|, n) = 1$ and $m \ge 1$, $(m n, m k)$ is a lifted cycle of
$F \in \mathcal{L}_1$ at $x$ if and only if $x$ has minimal period $m$ under $(F^n) - k$. -/
theorem isLiftedCycle_mul_iff_minimalPeriod (F : CircleDeg1Map) (x : ℝ) {n m : ℕ} {k : ℤ}
    (hn : 0 < n) (hcop : Nat.Coprime k.natAbs n) (hm : 1 ≤ m) :
    IsLiftedCycle F x (m * n) ((m : ℤ) * k) ↔
      minimalPeriod ((F ^ n).addConst (-(k : ℝ))) x = m := by
  let G : CircleDeg1Map := (F ^ n).addConst (-(k : ℝ))
  rw [isLiftedCycle_iff]
  constructor
  · rintro ⟨-, hFmn, hmin⟩
    have hGm : IsPeriodicPt G m x := by
      rw [IsPeriodicPt, IsFixedPt, F.iterate_pow_addConst n k m x, hFmn]; push_cast; ring
    refine le_antisymm (hGm.minimalPeriod_le hm) ?_
    by_contra! hlt
    have hd_pos : 0 < minimalPeriod G x := hGm.minimalPeriod_pos hm
    have hd_eq : G^[minimalPeriod G x] x = x := iterate_minimalPeriod
    rw [F.iterate_pow_addConst n k _ x] at hd_eq
    exact hmin (minimalPeriod G x * n) (Nat.mul_pos hd_pos hn)
      (Nat.mul_lt_mul_of_pos_right hlt hn) ((minimalPeriod G x : ℤ) * k) (by push_cast; linarith)
  · intro hmp
    have hGm : G^[m] x = x := by have h := iterate_minimalPeriod (f := G) (x := x); rwa [hmp] at h
    rw [F.iterate_pow_addConst n k m x] at hGm
    have hFmn : F^[m * n] x = x + ((m : ℤ) * k : ℤ) := by push_cast; linarith
    refine ⟨Nat.mul_pos hm hn, hFmn, fun q hq hqmn p hFq ↦ ?_⟩
    have h1 := F.iterate_mul_eq_add hFq (m * n)
    have h2 := F.iterate_mul_eq_add hFmn q
    rw [mul_comm (m * n) q, h2] at h1
    have hreal : ((m * n : ℕ) : ℝ) * (p : ℝ) = (q : ℝ) * (((m : ℤ) * k : ℤ) : ℝ) := by linarith
    have hnp_real : (n : ℝ) * (p : ℝ) = (q : ℝ) * (k : ℝ) :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)) (by push_cast at hreal ⊢; linarith)
    have hnp : (n : ℤ) * p = (q : ℤ) * k :=
      Int.cast_injective (α := ℝ) (by push_cast; exact hnp_real)
    have hdvd_mul : n ∣ k.natAbs * q := ⟨p.natAbs, by
      have habs := congr_arg Int.natAbs hnp
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs; linarith⟩
    obtain ⟨d, rfl⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd_mul
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
    have hd_lt : d < m := lt_of_mul_lt_mul_right (mul_comm n d ▸ hqmn) hn.le
    obtain rfl : p = (d : ℤ) * k := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne')
      (by push_cast at hnp ⊢; linarith)
    have hGd : IsPeriodicPt G d x := by
      rw [IsPeriodicPt, IsFixedPt, F.iterate_pow_addConst n k d x, mul_comm d n, hFq]
      push_cast; ring
    have := hGd.minimalPeriod_le hd_pos
    change minimalPeriod G x = m at hmp; omega

/-- A lifted cycle $(m, 0)$ ($m \ge 1$) of $G \in \mathcal{L}_1$ at $x \in \mathbb{R}$ is
equivalent to $x$ having minimal period $m$ under $G$ on $\mathbb{R}$. -/
theorem isLiftedCycle_zero_iff_minimalPeriod (G : CircleDeg1Map) (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    IsLiftedCycle G x m 0 ↔ minimalPeriod G x = m := by
  have h := G.isLiftedCycle_mul_iff_minimalPeriod x Nat.one_pos (k := 0) (by decide) hm
  have heq : (G ^ 1).addConst (-((0 : ℤ) : ℝ)) = G := by ext y; simp
  rw [heq, mul_one, mul_zero] at h
  exact h

/-- Over a reduced rational $k / n$ ($n > 0$, $\gcd(|k|, n) = 1$), the finite prong $m \ge 1$
belongs to `mrpSet F` if and only if $F$ admits a lifted cycle $(m n, m k)$. -/
theorem mem_mrpSet_fin_rat_iff (F : CircleDeg1Map) {n m : ℕ} {k : ℤ}
    (hn : 0 < n) (hcop : Nat.Coprime k.natAbs n) (hm : 1 ≤ m) :
    (((k : ℝ) / n, .fin m hm) : ModifiedRotPoint) ∈ mrpSet F ↔
      ∃ y : ℝ, IsLiftedCycle F y (m * n) ((m : ℤ) * k) := by
  rw [mem_mrpSet_fin_iff]
  constructor
  · rintro ⟨y, q, p', hcyc, hrat, hgcd⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcyc.pos.ne'
    have hmul : k * (q : ℤ) = p' * (n : ℤ) := Int.cast_injective (α := ℝ) (by
      push_cast; field_simp [hn_ne, hq_ne] at hrat; linarith)
    have habs : k.natAbs * q = p'.natAbs * n := by
      have h := congr_arg Int.natAbs hmul
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hq_eq : q = m * n := by
      calc q = 1 * q := (one_mul q).symm
        _ = Nat.gcd k.natAbs n * q := by rw [hcop.gcd_eq_one]
        _ = Nat.gcd (k.natAbs * q) (n * q) := (Nat.gcd_mul_right k.natAbs q n).symm
        _ = Nat.gcd (p'.natAbs * n) (q * n) := by rw [habs, mul_comm n q]
        _ = Nat.gcd p'.natAbs q * n := Nat.gcd_mul_right p'.natAbs n q
        _ = m * n := by rw [← hgcd]
    subst hq_eq
    have hp_eq : p' = (m : ℤ) * k := mul_right_cancel₀ (Int.natCast_ne_zero.mpr hn.ne')
      (by push_cast at hmul ⊢; linarith)
    subst hp_eq
    exact ⟨y, hcyc⟩
  · rintro ⟨y, hcyc⟩
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨y, m * n, (m : ℤ) * k, hcyc, ?_, ?_⟩
    · push_cast; rw [mul_div_mul_left _ _ hm_ne]
    · rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private lemma tendsto_pow_addConst_of_tendsto (H : CircleDeg1Map) {n : ℕ} (hn : 0 < n) (k : ℤ)
    {x ρ : ℝ} (h : Tendsto (fun N : ℕ ↦ (H^[N] x - x) / (N : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun m : ℕ ↦ (((H ^ n).addConst (-(k : ℝ)))^[m] x - x) / (m : ℝ))
      atTop (𝓝 ((n : ℝ) * ρ - k)) := by
  have hmul : Tendsto (fun m : ℕ ↦ m * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hn)⟩
  have ht := ((h.comp hmul).const_mul (n : ℝ)).sub_const (k : ℝ)
  refine ht.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp only [Function.comp_apply]
  rw [H.iterate_pow_addConst n k m x, Nat.cast_mul]
  field_simp [hm_ne, hn_ne]; ring

private lemma iterate_le_of_le_monotone {L U : CircleDeg1Map} (hLU : L ≤ U)
    (hmono : Monotone L ∨ Monotone U) (n : ℕ) (x : ℝ) : L^[n] x ≤ U^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ r ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    rcases hmono with hL | hU
    · exact (hL ih).trans (hLU _)
    · exact (hLU _).trans (hU ih)

private lemma translationNumber_pow_addConst_of_lift (M : CircleDeg1Map) (L : CircleDeg1Lift)
    (hL : ⇑L = M) {n : ℕ} (hn : 0 < n) (k : ℤ)
    (hMk : Monotone ((M ^ n).addConst (-(k : ℝ)))) :
    (((M ^ n).addConst (-(k : ℝ))).toCircleDeg1Lift hMk).translationNumber =
      (n : ℝ) * L.translationNumber - k := by
  have ht1 : Tendsto (fun m : ℕ ↦ (((M ^ n).addConst (-(k : ℝ)))^[m] 0 - 0) / (m : ℝ)) atTop
      (𝓝 (((M ^ n).addConst (-(k : ℝ))).toCircleDeg1Lift hMk).translationNumber) := by
    simpa only [_root_.CircleDeg1Lift.coe_pow, coe_toCircleDeg1Lift] using
      (((M ^ n).addConst (-(k : ℝ))).toCircleDeg1Lift hMk).tendsto_translationNumber 0
  have ht2 := tendsto_pow_addConst_of_tendsto M hn k (x := 0) (by
    simpa only [_root_.CircleDeg1Lift.coe_pow, hL] using L.tendsto_translationNumber 0)
  exact tendsto_nhds_unique ht1 ht2

/-- Lower-envelope translation number of $(F^n) - k$ equals $n \tau(F_\ell) - k$ ($n > 0$). -/
theorem lowerBoundLift_pow_addConst_translationNumber (F : CircleDeg1Map) {n : ℕ} (hn : 0 < n)
    (k : ℤ) : ((F ^ n).addConst (-(k : ℝ))).lowerBoundLift.translationNumber =
      (n : ℝ) * F.lowerBoundLift.translationNumber - k := by
  let G : CircleDeg1Map := (F ^ n).addConst (-(k : ℝ))
  let M : CircleDeg1Map := (F.lowerBoundMap ^ n).addConst (-(k : ℝ))
  have hM_mono : Monotone M := fun x y hxy ↦ by
    simp only [M, addConst_apply, coe_pow]; linarith [F.monotone_lowerBoundMap.iterate n hxy]
  have hMG : M ≤ G := fun x ↦ by
    simp only [M, G, addConst_apply, coe_pow]
    linarith [iterate_le_of_le_monotone F.lowerBoundMap_le_coe
      (Or.inl F.monotone_lowerBoundMap) n x]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hx_eq⟩ := (mem_rotSet_iff F _).mp (F.rotSet_eq_Icc ▸ left_mem_Icc.mpr
        F.lowerBoundLift_translationNumber_le_upperBoundLift_translationNumber)
    have ht := tendsto_pow_addConst_of_tendsto F hn k (hx_eq ▸ hx.tendsto_rotNum)
    have hG_mem : (n : ℝ) * F.lowerBoundLift.translationNumber - k ∈ rotSet G :=
      (mem_rotSet_iff G _).mpr ⟨x, (hasRotNum_of_tendsto ht).1, (hasRotNum_of_tendsto ht).2⟩
    rw [G.rotSet_eq_Icc] at hG_mem; exact hG_mem.1
  · rw [← translationNumber_pow_addConst_of_lift F.lowerBoundMap F.lowerBoundLift
      F.coe_lowerBoundLift hn k hM_mono]
    refine _root_.CircleDeg1Lift.translationNumber_mono fun x ↦ ?_
    rw [coe_toCircleDeg1Lift, coe_lowerBoundLift]
    have hle := lowerBoundMap_mono hMG x
    rwa [lowerBoundMap_eq_self_of_monotone hM_mono] at hle

/-- Upper-envelope translation number of $(F^n) - k$ equals $n \tau(F_u) - k$ ($n > 0$). -/
theorem upperBoundLift_pow_addConst_translationNumber (F : CircleDeg1Map) {n : ℕ} (hn : 0 < n)
    (k : ℤ) : ((F ^ n).addConst (-(k : ℝ))).upperBoundLift.translationNumber =
      (n : ℝ) * F.upperBoundLift.translationNumber - k := by
  let G : CircleDeg1Map := (F ^ n).addConst (-(k : ℝ))
  let M : CircleDeg1Map := (F.upperBoundMap ^ n).addConst (-(k : ℝ))
  have hM_mono : Monotone M := fun x y hxy ↦ by
    simp only [M, addConst_apply, coe_pow]; linarith [F.monotone_upperBoundMap.iterate n hxy]
  have hGM : G ≤ M := fun x ↦ by
    simp only [M, G, addConst_apply, coe_pow]
    linarith [iterate_le_of_le_monotone F.coe_le_upperBoundMap
      (Or.inr F.monotone_upperBoundMap) n x]
  refine le_antisymm ?_ ?_
  · rw [← translationNumber_pow_addConst_of_lift F.upperBoundMap F.upperBoundLift
      F.coe_upperBoundLift hn k hM_mono]
    refine _root_.CircleDeg1Lift.translationNumber_mono fun x ↦ ?_
    rw [coe_upperBoundLift, coe_toCircleDeg1Lift]
    have hle := upperBoundMap_mono hGM x
    rwa [upperBoundMap_eq_self_of_monotone hM_mono] at hle
  · obtain ⟨x, hx, hx_eq⟩ := (mem_rotSet_iff F _).mp (F.rotSet_eq_Icc ▸ right_mem_Icc.mpr
        F.lowerBoundLift_translationNumber_le_upperBoundLift_translationNumber)
    have ht := tendsto_pow_addConst_of_tendsto F hn k (hx_eq ▸ hx.tendsto_rotNum)
    have hG_mem : (n : ℝ) * F.upperBoundLift.translationNumber - k ∈ rotSet G :=
      (mem_rotSet_iff G _).mpr ⟨x, (hasRotNum_of_tendsto ht).1, (hasRotNum_of_tendsto ht).2⟩
    rw [G.rotSet_eq_Icc] at hG_mem; exact hG_mem.2

end CircleDeg1Map

end LiftedCycleReductions

section InteriorForcing

namespace CircleDeg1Map

/-- Attainment of `upperBoundMap F x` on the compact fundamental interval `[x - 1, x]`. -/
theorem exists_mem_Icc_eq_upperBoundMap (F : CircleDeg1Map) (x : ℝ) :
    ∃ y ∈ Icc (x - 1) x, F y = F.upperBoundMap x := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : x - 1 ≤ x)) F.continuous.continuousOn
  refine ⟨y, hy, le_antisymm (F.le_upperBoundMap hy.2)
    ((F.upperBoundMap_le_iff).mpr fun z hz ↦ ?_)⟩
  set k : ℤ := ⌊x - z⌋
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (sub_nonneg.mpr hz)
  have hzk : z + k ∈ Icc (x - 1) x :=
    ⟨by linarith [Int.lt_floor_add_one (x - z)], by linarith [Int.floor_le (x - z)]⟩
  have hFz : F z ≤ F (z + k) := by rw [F.map_add_int]; linarith
  exact hFz.trans (hmax hzk)

private lemma exists_lt_and_map_gt_and_map_lt_and_eq_upperBoundMap {G : CircleDeg1Map}
    (hneg : G.lowerBoundLift.translationNumber < 0)
    (hpos : 0 < G.upperBoundLift.translationNumber) :
    ∃ u v : ℝ, u < v ∧ v < G u ∧ G v < u ∧ G u = G.upperBoundMap v := by
  have hl : ∀ x : ℝ, G.lowerBoundMap x < x := fun x ↦ by
    simpa using G.lowerBoundLift.map_lt_of_translationNumber_lt_int (n := 0) (by simpa using hneg) x
  have hu : ∀ x : ℝ, x < G.upperBoundMap x := fun x ↦ by
    simpa using G.upperBoundLift.lt_map_of_int_lt_translationNumber (n := 0) (by simpa using hpos) x
  let S : Set ℝ := {y : ℝ | G y ≤ 0}
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := G.exists_mem_Icc_eq_lowerBoundMap 0
  have hy₀_lt : G y₀ < 0 := hy₀_eq.trans_lt (hl 0)
  have hSne : S.Nonempty := ⟨y₀, hy₀_lt.le⟩
  have hScl : IsClosed S := isClosed_Iic.preimage G.continuous
  have hSbdd : BddAbove S := ⟨dist G 1, fun y hy ↦ by
    have hb := (abs_le.mp (by simpa [coe_one, id] using G.abs_sub_le_dist 1 y)).1
    change G y ≤ 0 at hy; linarith⟩
  let v_star : ℝ := sSup S
  have hv_mem : G v_star ≤ 0 := hScl.csSup_mem hSne hSbdd
  have hv_nonneg : 0 ≤ v_star := hy₀_mem.1.trans (le_csSup hSbdd hy₀_lt.le)
  obtain ⟨u, hu_mem, hu_eq⟩ := G.exists_mem_Icc_eq_upperBoundMap v_star
  have hv_lt_Gu : v_star < G u := by rw [hu_eq]; exact hu v_star
  have hu_lt_v : u < v_star := lt_of_le_of_ne hu_mem.2 fun heq ↦ by
    rw [heq] at hv_lt_Gu; linarith
  rcases lt_or_ge 0 u with hu_pos | hu_nonpos
  · exact ⟨u, v_star, hu_lt_v, hv_lt_Gu, hv_mem.trans_lt hu_pos, hu_eq⟩
  · obtain ⟨w, hw_mem, hw_eq⟩ := G.exists_mem_Icc_eq_lowerBoundMap u
    have hGw_lt : G w < u := hw_eq.trans_lt (hl u)
    have hw_le_v : w ≤ v_star := le_csSup hSbdd (hGw_lt.le.trans hu_nonpos)
    have hu_lt_w : u < w := lt_of_le_of_ne hw_mem.1 fun heq ↦ by
      rw [← heq] at hGw_lt; linarith
    have hGu_eq_w : G u = G.upperBoundMap w := le_antisymm (G.le_upperBoundMap hw_mem.1)
      ((G.monotone_upperBoundMap hw_le_v).trans_eq hu_eq.symm)
    exact ⟨u, w, hu_lt_w, hw_le_v.trans_lt hv_lt_Gu, hGw_lt, hGu_eq_w⟩

/-- **Zero-interior periodic forcing**: if $G \in \mathcal{L}_1$ satisfies
$\tau(G_\ell) < 0 < \tau(G_u)$, then for every $m \ge 1$ there exists $x \in \mathbb{R}$ of
minimal period $m$ under $G$. -/
theorem exists_minimalPeriod_of_translationNumber_neg_pos {G : CircleDeg1Map}
    (hneg : G.lowerBoundLift.translationNumber < 0)
    (hpos : 0 < G.upperBoundLift.translationNumber) {m : ℕ} (hm : 1 ≤ m) :
    ∃ x : ℝ, minimalPeriod G x = m := by
  obtain ⟨u, v, huv, _hv_lt_Gu, hGv_lt_u, hGu_eq⟩ :=
    exists_lt_and_map_gt_and_map_lt_and_eq_upperBoundMap hneg hpos
  let z : ℝ := G u
  obtain ⟨b₁, hb₁_mem, hb₁_eq⟩ := G.exists_mem_Icc_eq_upperBoundMap z
  have hz_lt_Gb₁ : z < G b₁ := by
    rw [hb₁_eq]
    simpa using G.upperBoundLift.lt_map_of_int_lt_translationNumber (n := 0) (by simpa using hpos) z
  have hv_lt_b₁ : v < b₁ := by
    by_contra! hle
    linarith [G.le_upperBoundMap hle, hGu_eq]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (G.continuous.continuousAt (x := v)) (u - G v) (sub_pos.mpr hGv_lt_u)
  let η : ℝ := min ((v - u) / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr huv)) (half_pos hδ_pos)
  let v' : ℝ := v - η
  have huv' : u < v' := by dsimp [v', η]; linarith [min_le_left ((v - u) / 2) (δ / 2)]
  have hv'v : v' < v := by dsimp [v']; linarith
  have hGv'_lt_u : G v' < u := by
    have hd : dist (G v') (G v) < u - G v := hδ (by
      rw [Real.dist_eq, show v' - v = -η by dsimp [v']; ring, abs_neg, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  have hdisj : Disjoint (Icc u v') (Icc v b₁) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hcov01 : CoversInterval G (Icc u v') (Icc v b₁) :=
    coversInterval_Icc_of_ge_of_le huv'.le G.continuous.continuousOn
      (hGv'_lt_u.trans huv).le hb₁_mem.2
  have hcov_big : CoversInterval G (Icc v b₁) (Icc u b₁) :=
    coversInterval_Icc_of_le_of_le hv_lt_b₁.le G.continuous.continuousOn
      hGv_lt_u.le (hb₁_mem.2.trans hz_lt_Gb₁.le)
  have hcov10 : CoversInterval G (Icc v b₁) (Icc u v') :=
    hcov_big.mono Subset.rfl (Icc_subset_Icc_right (hv'v.trans hv_lt_b₁).le)
  have hcov11 : CoversInterval G (Icc v b₁) (Icc v b₁) :=
    hcov_big.mono Subset.rfl (Icc_subset_Icc_left huv.le)
  obtain ⟨x, -, hx⟩ := exists_minimalPeriod_of_periodThreePattern_disjoint G.continuous
    huv'.le hv_lt_b₁.le hdisj hcov01 hcov10 hcov11 hm
  exact ⟨x, hx⟩

/-- If $\tau(G_\ell) < 0 < \tau(G_u)$, then $G$ admits a lifted cycle $(m, 0)$ for every
$m \ge 1$. -/
theorem exists_isLiftedCycle_zero_of_translationNumber_neg_pos {G : CircleDeg1Map}
    (hneg : G.lowerBoundLift.translationNumber < 0)
    (hpos : 0 < G.upperBoundLift.translationNumber) {m : ℕ} (hm : 1 ≤ m) :
    ∃ x : ℝ, IsLiftedCycle G x m 0 := by
  obtain ⟨x, hx⟩ := exists_minimalPeriod_of_translationNumber_neg_pos hneg hpos hm
  exact ⟨x, (G.isLiftedCycle_zero_iff_minimalPeriod x hm).mpr hx⟩

/-- **Interior rational lifted-cycle forcing**: if $k / n$ ($n > 0$, $\gcd(|k|, n) = 1$) lies in
the open rotation interval $(\tau(F_\ell), \tau(F_u))$, then for every $m \ge 1$ there exists
$x \in \mathbb{R}$ such that $(m n, m k)$ is a lifted cycle of $F$ at $x$. -/
theorem exists_isLiftedCycle_of_mem_Ioo_rotSet (F : CircleDeg1Map) {k : ℤ} {n m : ℕ}
    (hn : 0 < n) (hcop : Nat.Coprime k.natAbs n)
    (hmem : (k : ℝ) / n ∈ Ioo F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber)
    (hm : 1 ≤ m) :
    ∃ x : ℝ, IsLiftedCycle F x (m * n) ((m : ℤ) * k) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hneg : ((F ^ n).addConst (-(k : ℝ))).lowerBoundLift.translationNumber < 0 := by
    rw [F.lowerBoundLift_pow_addConst_translationNumber hn k]
    have hlt := (lt_div_iff₀' hn_pos).mp hmem.1; linarith
  have hpos : 0 < ((F ^ n).addConst (-(k : ℝ))).upperBoundLift.translationNumber := by
    rw [F.upperBoundLift_pow_addConst_translationNumber hn k]
    have hgt := (div_lt_iff₀' hn_pos).mp hmem.2; linarith
  obtain ⟨x, hx⟩ := exists_minimalPeriod_of_translationNumber_neg_pos hneg hpos hm
  exact ⟨x, (F.isLiftedCycle_mul_iff_minimalPeriod x hn hcop hm).mpr hx⟩

/-- Every rational $r \in (\tau(F_\ell), \tau(F_u))$ realizes every Sharkovsky prong level
$a \in \mathcal{P}$ in `mrpSet F`. -/
theorem mem_mrpSet_of_mem_Ioo_rotSet (F : CircleDeg1Map) {r : ℚ}
    (hmem : (r : ℝ) ∈ Ioo F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber)
    (a : ModifiedRotProng) : ((r : ℝ), a) ∈ mrpSet F := by
  have hr_eq : (r : ℝ) = (r.num : ℝ) / r.den := by rw [Rat.cast_def]
  cases a with
  | zero =>
    rw [mem_mrpSet_zero_iff, F.rotSet_eq_Icc]
    exact ⟨hmem.1.le, hmem.2.le⟩
  | fin m hm =>
    rw [hr_eq, F.mem_mrpSet_fin_rat_iff r.pos r.reduced hm]
    exact F.exists_isLiftedCycle_of_mem_Ioo_rotSet r.pos r.reduced (hr_eq ▸ hmem) hm
  | twoPowInfty =>
    rw [mem_mrpSet_twoPowInfty_iff]; intro j
    rw [hr_eq, F.mem_mrpSet_fin_rat_iff r.pos r.reduced Nat.one_le_two_pow]
    exact F.exists_isLiftedCycle_of_mem_Ioo_rotSet r.pos r.reduced (hr_eq ▸ hmem) Nat.one_le_two_pow

end CircleDeg1Map

end InteriorForcing

section ProngFibersAndEndpoints

/-- Every subset $P \subseteq \mathcal{P}$ containing `zero`, downward-closed under
`ModifiedRotProng.MemTail`, and closed under the limit rule
`((∀ k, fin (2 ^ k) _ ∈ P) → twoPowInfty ∈ P)` is the Sharkovsky tail of a unique prong
$a_0 \in \mathcal{P}$. -/
theorem ModifiedRotProng.existsUnique_memTail_iff {P : Set ModifiedRotProng}
    (hzero : .zero ∈ P)
    (hdown : ∀ ⦃a b : ModifiedRotProng⦄, b ∈ P → a.MemTail b → a ∈ P)
    (htwo : (∀ k : ℕ, .fin (2 ^ k) Nat.one_le_two_pow ∈ P) → .twoPowInfty ∈ P) :
    ∃! a₀ : ModifiedRotProng, ∀ a : ModifiedRotProng, a ∈ P ↔ a.MemTail a₀ := by
  classical
  have hunique : ∀ a₁ a₂ : ModifiedRotProng,
      (∀ a, a ∈ P ↔ a.MemTail a₁) → (∀ a, a ∈ P ↔ a.MemTail a₂) → a₁ = a₂ :=
    fun a₁ a₂ h₁ h₂ ↦ le_antisymm
      (memTail_iff_le.mp ((h₂ a₁).mp ((h₁ a₁).mpr a₁.memTail_refl)))
      (memTail_iff_le.mp ((h₁ a₂).mp ((h₂ a₂).mpr a₂.memTail_refl)))
  suffices hex : ∃ a₀ : ModifiedRotProng, ∀ a : ModifiedRotProng, a ∈ P ↔ a.MemTail a₀ by
    obtain ⟨a₀, ha₀⟩ := hex; exact ⟨a₀, ha₀, fun b hb ↦ hunique b a₀ hb ha₀⟩
  by_cases hodd_ex : ∃ (m : ℕ) (hm : 1 ≤ m), 1 < oddPart m ∧ .fin m hm ∈ P
  · let Q₁ : ℕ → Prop := fun k ↦
      ∃ (m : ℕ) (hm : 1 ≤ m), 1 < oddPart m ∧ dyadicValuation m = k ∧ .fin m hm ∈ P
    have hQ₁ : ∃ k, Q₁ k := by
      obtain ⟨m, hm, ho, hmP⟩ := hodd_ex; exact ⟨dyadicValuation m, m, hm, ho, rfl, hmP⟩
    set k₀ := Nat.find hQ₁
    have hk₀_min : ∀ k < k₀, ¬ Q₁ k := fun k hk ↦ Nat.find_min hQ₁ hk
    let Q₂ : ℕ → Prop := fun q ↦ ∃ (m : ℕ) (hm : 1 ≤ m),
      1 < oddPart m ∧ dyadicValuation m = k₀ ∧ oddPart m = q ∧ .fin m hm ∈ P
    have hQ₂ : ∃ q, Q₂ q := by
      obtain ⟨m, hm, ho, hv, hmP⟩ := Nat.find_spec hQ₁; exact ⟨oddPart m, m, hm, ho, hv, rfl, hmP⟩
    set q₀ := Nat.find hQ₂
    obtain ⟨m₀, hm₀, hodd₀, hv₀, hq₀, hm₀P⟩ := Nat.find_spec hQ₂
    have hq₀_min : ∀ q < q₀, ¬ Q₂ q := fun q hq ↦ Nat.find_min hQ₂ hq
    refine ⟨.fin m₀ hm₀, fun a ↦ ⟨fun ha ↦ ?_, hdown hm₀P⟩⟩
    cases a with
    | zero => exact zero_memTail _
    | twoPowInfty => rw [twoPowInfty_memTail_fin_iff]; exact hodd₀
    | fin n hn =>
      rw [fin_memTail_fin_iff, sharkovskiiLe_iff]
      refine ⟨hm₀, hn, ?_⟩
      have hn_pos : 0 < oddPart n := oddPart_pos (by omega)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn_odd
      · exact Or.inr ⟨hm₀, hn, Or.inr (Or.inl ⟨hodd₀, hn1.symm⟩)⟩
      · have hk_le : k₀ ≤ dyadicValuation n := not_lt.mp fun hlt ↦
          hk₀_min _ hlt ⟨n, hn, hn_odd, rfl, ha⟩
        rcases lt_or_eq_of_le hk_le with hk_lt | hk_eq
        · exact Or.inr ⟨hm₀, hn, Or.inl ⟨hodd₀, hn_odd, Or.inl (hv₀ ▸ hk_lt)⟩⟩
        · have hq_le : q₀ ≤ oddPart n := not_lt.mp fun hlt ↦
            hq₀_min _ hlt ⟨n, hn, hn_odd, hk_eq.symm, rfl, ha⟩
          rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
          · exact Or.inr ⟨hm₀, hn, Or.inl ⟨hodd₀, hn_odd, Or.inr ⟨hv₀.trans hk_eq, hq₀ ▸ hq_lt⟩⟩⟩
          · exact Or.inl (eq_of_dyadicValuation_eq_of_oddPart_eq
              (hv₀.trans hk_eq) (hq₀.trans hq_eq))
  · push Not at hodd_ex
    have hodd1 : ∀ {n : ℕ} (hn : 1 ≤ n), .fin n hn ∈ P → oddPart n = 1 := fun {n} hn ha ↦ by
      have := oddPart_pos (by omega : n ≠ 0); have := hodd_ex n hn
      by_contra hne; exact this (by omega) ha
    have hpow_le : ∀ {i j : ℕ}, i ≤ j → SharkovskiiLe (2 ^ j) (2 ^ i) := fun {i j} hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact sharkovskiiLe_refl Nat.one_le_two_pow
      · exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Or.inr (sharkovskiiLt_two_pow_of_gt hlt)⟩
    by_cases h1 : (.fin 1 le_rfl : ModifiedRotProng) ∈ P
    · by_cases hall : ∀ k : ℕ, (.fin (2 ^ k) Nat.one_le_two_pow : ModifiedRotProng) ∈ P
      · refine ⟨.twoPowInfty, fun a ↦ ⟨fun ha ↦ ?_, hdown (htwo hall)⟩⟩
        cases a with
        | zero => exact zero_memTail _
        | twoPowInfty => exact twoPowInfty_memTail_twoPowInfty
        | fin n hn => exact (fin_memTail_twoPowInfty_iff hn).mpr (hodd1 hn ha)
      · push Not at hall
        let k_bad := Nat.find hall
        have hk_bad_not : (.fin (2 ^ k_bad) Nat.one_le_two_pow : ModifiedRotProng) ∉ P :=
          Nat.find_spec hall
        have hk_pos : 1 ≤ k_bad := Nat.pos_of_ne_zero fun h0 ↦
          hk_bad_not (by simpa [h0] using h1)
        let k₀ := k_bad - 1
        have hk₀_mem : (.fin (2 ^ k₀) Nat.one_le_two_pow : ModifiedRotProng) ∈ P :=
          not_not.mp (Nat.find_min hall (by omega : k₀ < k_bad))
        refine ⟨.fin (2 ^ k₀) Nat.one_le_two_pow, fun a ↦ ⟨fun ha ↦ ?_, hdown hk₀_mem⟩⟩
        cases a with
        | zero => exact zero_memTail _
        | twoPowInfty =>
          exact (hk_bad_not (hdown ha ((fin_memTail_twoPowInfty_iff Nat.one_le_two_pow).mpr
            (oddPart_two_pow k_bad)))).elim
        | fin n hn =>
          have hn_eq : n = 2 ^ dyadicValuation n := oddPart_eq_one_iff.mp (hodd1 hn ha)
          have hv_lt : dyadicValuation n < k_bad := not_le.mp fun hge ↦
            hk_bad_not (hdown ha ((fin_memTail_fin_iff Nat.one_le_two_pow hn).mpr
              (hn_eq ▸ hpow_le hge)))
          exact (fin_memTail_fin_iff hn Nat.one_le_two_pow).mpr (hn_eq ▸ hpow_le (by omega))
    · refine ⟨.zero, fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ (memTail_zero_iff a).mp ha ▸ hzero⟩⟩
      rw [memTail_zero_iff]
      cases a with
      | zero => rfl
      | fin n hn =>
        exact (h1 (hdown ha ((fin_memTail_fin_iff le_rfl hn).mpr (sharkovskiiLe_one hn)))).elim
      | twoPowInfty =>
        exact (h1 (hdown ha ((fin_memTail_twoPowInfty_iff le_rfl).mpr oddPart_one))).elim

namespace CircleDeg1Map

/-- Every point of `mrpSet F` projects onto `rotSet F` in its first coordinate. -/
theorem fst_mem_rotSet_of_mem_mrpSet (F : CircleDeg1Map) {p : ModifiedRotPoint}
    (hp : p ∈ mrpSet F) : p.1 ∈ rotSet F := by
  rcases p with ⟨x, a⟩; cases a with
  | zero => exact (mem_mrpSet_zero_iff F x).mp hp
  | fin m hm =>
    obtain ⟨y, q, p', hcyc, rfl, -⟩ := (mem_mrpSet_fin_iff F x m hm).mp hp
    exact (mem_rotSet_iff F _).mpr
      ⟨y, F.hasRotNum_of_isLiftedCycle hcyc, F.rotNum_of_isLiftedCycle hcyc⟩
  | twoPowInfty =>
    obtain ⟨y, q, p', hcyc, rfl, -⟩ :=
      (mem_mrpSet_fin_iff F x (2 ^ 0) Nat.one_le_two_pow).mp
        ((mem_mrpSet_twoPowInfty_iff F x).mp hp 0)
    exact (mem_rotSet_iff F _).mpr
      ⟨y, F.hasRotNum_of_isLiftedCycle hcyc, F.rotNum_of_isLiftedCycle hcyc⟩

/-- **Sharkovsky downward closure of `mrpSet F`**: if $(x, b) \in L(F)$ and $a$ lies in the
Sharkovsky tail of $b$, then $(x, a) \in L(F)$. -/
theorem mem_mrpSet_of_memTail (F : CircleDeg1Map) {x : ℝ} {a b : ModifiedRotProng}
    (hb : (x, b) ∈ mrpSet F) (hab : a.MemTail b) : (x, a) ∈ mrpSet F := by
  rcases eq_or_ne a .zero with rfl | ha0
  · rw [mem_mrpSet_zero_iff]; exact F.fst_mem_rotSet_of_mem_mrpSet hb
  · rcases eq_or_ne b .zero with rfl | hb0
    · exact absurd ((ModifiedRotProng.memTail_zero_iff a).mp hab) ha0
    · obtain ⟨r, rfl⟩ := isRat_of_mem_mrpSet_ne_zero hb hb0
      have hr_eq : (r : ℝ) = (r.num : ℝ) / r.den := by rw [Rat.cast_def]
      have hstep : ∀ {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m'),
          ((r : ℝ), .fin m hm) ∈ mrpSet F → SharkovskiiLe m m' →
            ((r : ℝ), .fin m' hm') ∈ mrpSet F := fun {m m'} hm hm' hm_in hle ↦ by
        rw [hr_eq, F.mem_mrpSet_fin_rat_iff r.pos r.reduced hm] at hm_in
        obtain ⟨y₀, hy₀⟩ := hm_in
        have hmp := (F.isLiftedCycle_mul_iff_minimalPeriod y₀ r.pos r.reduced hm).mp hy₀
        obtain ⟨y, hy⟩ := exists_minimalPeriod_of_sharkovskiiLe
          ((F ^ r.den).addConst (-(r.num : ℝ))).continuous hmp hm hm' hle
        rw [hr_eq, F.mem_mrpSet_fin_rat_iff r.pos r.reduced hm']
        exact ⟨y, (F.isLiftedCycle_mul_iff_minimalPeriod y r.pos r.reduced hm').mpr hy⟩
      cases b with
      | zero => exact (hb0 rfl).elim
      | fin m hm =>
        cases a with
        | zero => exact (ha0 rfl).elim
        | fin m' hm' =>
          exact hstep hm hm' hb ((ModifiedRotProng.fin_memTail_fin_iff hm' hm).mp hab)
        | twoPowInfty =>
          rw [mem_mrpSet_twoPowInfty_iff]; intro j
          have hmem_j : (ModifiedRotProng.fin (2 ^ j) Nat.one_le_two_pow).MemTail (.fin m hm) :=
            ModifiedRotProng.memTail_trans
              ((ModifiedRotProng.fin_memTail_twoPowInfty_iff Nat.one_le_two_pow).mpr
                (oddPart_two_pow j)) hab
          exact hstep hm Nat.one_le_two_pow hb
            ((ModifiedRotProng.fin_memTail_fin_iff Nat.one_le_two_pow hm).mp hmem_j)
      | twoPowInfty =>
        cases a with
        | zero => exact (ha0 rfl).elim
        | twoPowInfty => exact hb
        | fin m' hm' =>
          obtain ⟨j, rfl⟩ : ∃ j : ℕ, m' = 2 ^ j :=
            ⟨dyadicValuation m',
              oddPart_eq_one_iff.mp ((ModifiedRotProng.fin_memTail_twoPowInfty_iff hm').mp hab)⟩
          exact (mem_mrpSet_twoPowInfty_iff F (r : ℝ)).mp hb j

/-- Every reduced rational $k / n \in \mathrm{Rot}(F)$ ($n > 0$, $\gcd(|k|, n) = 1$) is realized by
a primitive lifted cycle $(n, k)$ of $F$. -/
theorem exists_isLiftedCycle_of_mem_rotSet (F : CircleDeg1Map) {k : ℤ} {n : ℕ}
    (hn : 0 < n) (hcop : Nat.Coprime k.natAbs n) (hmem : (k : ℝ) / n ∈ rotSet F) :
    ∃ x : ℝ, IsLiftedCycle F x n k := by
  rw [F.rotSet_eq_Icc] at hmem
  have hα : (k : ℝ) / n ∈ Icc (F.waterLevelLift 0).translationNumber
      (F.waterLevelLift (dist F F.lowerBoundMap)).translationNumber := by
    simpa [waterLevelLift_zero, waterLevelLift_dist] using hmem
  obtain ⟨μ, hμ, hμ_eq⟩ := intermediate_value_Icc dist_nonneg
    (continuous_waterLevelLift_translationNumber F).continuousOn hα
  have hμ_lift : (F.waterLevelMap μ).toCircleDeg1Lift (F.monotone_waterLevelMap μ) =
      F.waterLevelLift μ := by ext y; simp [coe_waterLevelLift]
  obtain ⟨x, hcyc, hx_disj⟩ := (F.waterLevelMap μ).exists_isLiftedCycle_disjoint_constancyLocus
    (F.monotone_waterLevelMap μ) hn hcop (by simpa only [hμ_lift] using hμ_eq)
  have hiter : ∀ j : ℕ, F^[j] x = (F.waterLevelMap μ)^[j] x := fun j ↦ by
    induction j with
    | zero => rfl
    | succ s ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact (F.waterLevelMap_eq_of_notMem_constancyLocus hμ.1 (by simpa using hx_disj s 0)).symm
  refine ⟨x, (isLiftedCycle_iff F x n k).mpr ⟨hcyc.pos, ?_, fun d hd hdn m hFd ↦
    ((isLiftedCycle_iff _ _ _ _).mp hcyc).2.2 d hd hdn m (by rwa [← hiter d])⟩⟩
  rw [hiter n, hcyc.iterate_eq]

/-- Above every $x \in \mathrm{Rot}(F)$, there is a unique Sharkovsky prong $a_0 \in \mathcal{P}$
whose tail equals $\{a \in \mathcal{P} \mid (x, a) \in L(F)\}$. -/
theorem existsUnique_mrpProng_of_mem_rotSet (F : CircleDeg1Map) {x : ℝ}
    (hx : x ∈ rotSet F) :
    ∃! a₀ : ModifiedRotProng, ∀ a : ModifiedRotProng, (x, a) ∈ mrpSet F ↔ a.MemTail a₀ :=
  ModifiedRotProng.existsUnique_memTail_iff (P := {a : ModifiedRotProng | (x, a) ∈ mrpSet F})
    ((mem_mrpSet_zero_iff F x).mpr hx)
    (fun _ _ hb hab ↦ F.mem_mrpSet_of_memTail hb hab)
    (fun hall ↦ (mem_mrpSet_twoPowInfty_iff F x).mpr hall)

/-- Canonical Sharkovsky prong height of `mrpSet F` above $x \in \mathbb{R}$ (equal to `.zero`
outside `rotSet F`). -/
noncomputable def mrpProng (F : CircleDeg1Map) (x : ℝ) : ModifiedRotProng := by
  classical
  exact if hx : x ∈ rotSet F then (F.existsUnique_mrpProng_of_mem_rotSet hx).choose else .zero

lemma mrpProng_def (F : CircleDeg1Map) (x : ℝ) :
    F.mrpProng x = @dite _ (x ∈ rotSet F) (Classical.propDecidable _)
      (fun hx ↦ (F.existsUnique_mrpProng_of_mem_rotSet hx).choose) (fun _ ↦ .zero) := by rfl

/-- Above any $x \in \mathrm{Rot}(F)$, `mrpSet F` coincides with the Sharkovsky tail of
`F.mrpProng x`. -/
theorem mem_mrpSet_iff_memTail_mrpProng (F : CircleDeg1Map) {x : ℝ} (hx : x ∈ rotSet F)
    (a : ModifiedRotProng) : (x, a) ∈ mrpSet F ↔ a.MemTail (F.mrpProng x) := by
  have hdef : F.mrpProng x = (F.existsUnique_mrpProng_of_mem_rotSet hx).choose := by
    simp [mrpProng_def, hx]
  rw [hdef]
  exact (F.existsUnique_mrpProng_of_mem_rotSet hx).choose_spec.1 a

/-- Outside `rotSet F`, `F.mrpProng x = .zero`. -/
theorem mrpProng_eq_zero_of_notMem_rotSet (F : CircleDeg1Map) {x : ℝ} (hx : x ∉ rotSet F) :
    F.mrpProng x = .zero := by
  simp [mrpProng_def, hx]

/-- `F.mrpProng x ≠ .zero` holds if and only if $x \in \mathrm{Rot}(F)$ and $x \in \mathbb{Q}$. -/
theorem mrpProng_ne_zero_iff (F : CircleDeg1Map) (x : ℝ) :
    F.mrpProng x ≠ .zero ↔ x ∈ rotSet F ∧ ∃ r : ℚ, (r : ℝ) = x := by
  constructor
  · intro hne
    have hx : x ∈ rotSet F := by
      by_contra hnot; exact hne (F.mrpProng_eq_zero_of_notMem_rotSet hnot)
    have hmem : (x, F.mrpProng x) ∈ mrpSet F :=
      (F.mem_mrpSet_iff_memTail_mrpProng hx _).mpr (F.mrpProng x).memTail_refl
    exact ⟨hx, isRat_of_mem_mrpSet_ne_zero hmem hne⟩
  · rintro ⟨hx, r, rfl⟩
    intro hzero
    have hr_eq : (r : ℝ) = (r.num : ℝ) / r.den := by rw [Rat.cast_def]
    obtain ⟨y, hy⟩ := F.exists_isLiftedCycle_of_mem_rotSet r.pos r.reduced (hr_eq ▸ hx)
    have h1 : ((r : ℝ), .fin 1 le_rfl) ∈ mrpSet F := by
      rw [hr_eq, F.mem_mrpSet_fin_rat_iff r.pos r.reduced le_rfl]
      exact ⟨y, by simpa using hy⟩
    have htail := (F.mem_mrpSet_iff_memTail_mrpProng hx (.fin 1 le_rfl)).mp h1
    rw [hzero, ModifiedRotProng.memTail_zero_iff] at htail
    exact ModifiedRotProng.noConfusion htail

/-- Canonical lower modified-rotation endpoint $(\tau(F_\ell), \mathrm{mrpProng}_F(\tau(F_\ell)))$.
-/
noncomputable def lowerMrpEndpoint (F : CircleDeg1Map) : ModifiedRotPoint :=
  (F.lowerBoundLift.translationNumber, F.mrpProng F.lowerBoundLift.translationNumber)

lemma lowerMrpEndpoint_def (F : CircleDeg1Map) : F.lowerMrpEndpoint =
    (F.lowerBoundLift.translationNumber, F.mrpProng F.lowerBoundLift.translationNumber) := by rfl

@[simp, grind =] lemma lowerMrpEndpoint_fst (F : CircleDeg1Map) :
    F.lowerMrpEndpoint.1 = F.lowerBoundLift.translationNumber := by rfl

@[simp, grind =] lemma lowerMrpEndpoint_snd (F : CircleDeg1Map) :
    F.lowerMrpEndpoint.2 = F.mrpProng F.lowerBoundLift.translationNumber := by rfl

/-- Canonical upper modified-rotation endpoint $(\tau(F_u), \mathrm{mrpProng}_F(\tau(F_u)))$. -/
noncomputable def upperMrpEndpoint (F : CircleDeg1Map) : ModifiedRotPoint :=
  (F.upperBoundLift.translationNumber, F.mrpProng F.upperBoundLift.translationNumber)

lemma upperMrpEndpoint_def (F : CircleDeg1Map) : F.upperMrpEndpoint =
    (F.upperBoundLift.translationNumber, F.mrpProng F.upperBoundLift.translationNumber) := by rfl

@[simp, grind =] lemma upperMrpEndpoint_fst (F : CircleDeg1Map) :
    F.upperMrpEndpoint.1 = F.upperBoundLift.translationNumber := by rfl

@[simp, grind =] lemma upperMrpEndpoint_snd (F : CircleDeg1Map) :
    F.upperMrpEndpoint.2 = F.mrpProng F.upperBoundLift.translationNumber := by rfl

end CircleDeg1Map

end ProngFibersAndEndpoints

section MisiurewiczCharacterization

namespace CircleDeg1Map

/-- **Misiurewicz's Characterization Theorem (canonical endpoint form)**: for every
$F \in \mathcal{L}_1$, its modified rotation set `mrpSet F` equals the modified convex hull
`mrpConvexHull {F.lowerMrpEndpoint, F.upperMrpEndpoint}` of its lower and upper modified-rotation
endpoints. -/
theorem mrpSet_eq_mrpConvexHull (F : CircleDeg1Map) :
    mrpSet F = mrpConvexHull {F.lowerMrpEndpoint, F.upperMrpEndpoint} := by
  have hle_tau := F.lowerBoundLift_translationNumber_le_upperBoundLift_translationNumber
  have ht₁_mem : F.lowerBoundLift.translationNumber ∈ rotSet F := by
    rw [F.rotSet_eq_Icc]; exact left_mem_Icc.mpr hle_tau
  have ht₂_mem : F.upperBoundLift.translationNumber ∈ rotSet F := by
    rw [F.rotSet_eq_Icc]; exact right_mem_Icc.mpr hle_tau
  ext ⟨x, a⟩
  rw [mem_mrpConvexHull_iff]
  constructor
  · intro hp
    have hx_rot : x ∈ rotSet F := F.fst_mem_rotSet_of_mem_mrpSet hp
    have hx_Icc : x ∈ Icc F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber :=
      F.rotSet_eq_Icc ▸ hx_rot
    rcases eq_or_lt_of_le hx_Icc.1 with rfl | ht₁x
    · exact Or.inr ⟨F.lowerMrpEndpoint, Or.inl rfl, rfl,
        (F.mem_mrpSet_iff_memTail_mrpProng ht₁_mem a).mp hp⟩
    · rcases eq_or_lt_of_le hx_Icc.2 with rfl | hxt₂
      · exact Or.inr ⟨F.upperMrpEndpoint, Or.inr (mem_singleton_iff.mpr rfl), rfl,
          (F.mem_mrpSet_iff_memTail_mrpProng ht₂_mem a).mp hp⟩
      · refine Or.inl ⟨F.lowerMrpEndpoint, Or.inl rfl, F.upperMrpEndpoint,
          Or.inr (mem_singleton_iff.mpr rfl), ht₁x, hxt₂, ?_⟩
        rcases eq_or_ne a .zero with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr (isRat_of_mem_mrpSet_ne_zero hp hne)
  · rintro (⟨q₁, hq₁, q₂, hq₂, h1, h2, hzr⟩ | ⟨p₀, hp₀, hxp₀, htail⟩)
    · have ht₁_le_q₁ : F.lowerBoundLift.translationNumber ≤ q₁.1 := by
        rcases hq₁ with rfl | hq₁'
        · exact le_rfl
        · rw [mem_singleton_iff.mp hq₁']; exact hle_tau
      have hq₂_le_t₂ : q₂.1 ≤ F.upperBoundLift.translationNumber := by
        rcases hq₂ with rfl | hq₂'
        · exact hle_tau
        · rw [mem_singleton_iff.mp hq₂']; exact le_rfl
      have hx_Ioo : x ∈ Ioo F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber :=
        ⟨ht₁_le_q₁.trans_lt h1, h2.trans_le hq₂_le_t₂⟩
      rcases hzr with rfl | ⟨r, rfl⟩
      · rw [mem_mrpSet_zero_iff, F.rotSet_eq_Icc]; exact ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
      · exact F.mem_mrpSet_of_mem_Ioo_rotSet hx_Ioo a
    · rcases hp₀ with rfl | hp₀'
      · dsimp only [lowerMrpEndpoint_fst, lowerMrpEndpoint_snd] at hxp₀ htail
        rw [← hxp₀]; exact (F.mem_mrpSet_iff_memTail_mrpProng ht₁_mem a).mpr htail
      · rw [mem_singleton_iff.mp hp₀'] at hxp₀ htail
        dsimp only [upperMrpEndpoint_fst, upperMrpEndpoint_snd] at hxp₀ htail
        rw [← hxp₀]; exact (F.mem_mrpSet_iff_memTail_mrpProng ht₂_mem a).mpr htail

/-- Every modified rotation set `mrpSet F` ($F \in \mathcal{L}_1$) is closed under `mrpConvexHull`.
-/
@[simp, grind =] theorem mrpConvexHull_mrpSet (F : CircleDeg1Map) :
    mrpConvexHull (mrpSet F) = mrpSet F := by
  rw [F.mrpSet_eq_mrpConvexHull, mrpConvexHull_idem]

/-- **Misiurewicz's Characterization Theorem**: for every $F \in \mathcal{L}_1$, there exist
modified rotation pairs $p_1, p_2 \in \mathbb{M}$ over $\tau(F_\ell)$ and $\tau(F_u)$ such that
$p_i$ has nonzero prong whenever its first coordinate is rational, and
$\mathrm{mrp}(F) = \mathrm{conv}_{\mathbb{M}}(\{p_1, p_2\})$. -/
theorem exists_endpoints_mrpSet_eq_mrpConvexHull (F : CircleDeg1Map) :
    ∃ p₁ p₂ : ModifiedRotPoint,
      p₁.1 = F.lowerBoundLift.translationNumber ∧
      p₂.1 = F.upperBoundLift.translationNumber ∧
      ((∃ r : ℚ, (r : ℝ) = p₁.1) → p₁.2 ≠ .zero) ∧
      ((∃ r : ℚ, (r : ℝ) = p₂.1) → p₂.2 ≠ .zero) ∧
      mrpSet F = mrpConvexHull {p₁, p₂} := by
  have hle_tau := F.lowerBoundLift_translationNumber_le_upperBoundLift_translationNumber
  have ht₁_mem : F.lowerBoundLift.translationNumber ∈ rotSet F :=
    F.rotSet_eq_Icc ▸ left_mem_Icc.mpr hle_tau
  have ht₂_mem : F.upperBoundLift.translationNumber ∈ rotSet F :=
    F.rotSet_eq_Icc ▸ right_mem_Icc.mpr hle_tau
  exact ⟨F.lowerMrpEndpoint, F.upperMrpEndpoint, rfl, rfl,
    fun hr ↦ (F.mrpProng_ne_zero_iff _).mpr ⟨ht₁_mem, hr⟩,
    fun hr ↦ (F.mrpProng_ne_zero_iff _).mpr ⟨ht₂_mem, hr⟩,
    F.mrpSet_eq_mrpConvexHull⟩

end CircleDeg1Map

end MisiurewiczCharacterization

section Witnesses

namespace CircleDeg1Map

private lemma mrpProng_eq_fin_one_of_minimalPeriod_eq_one (F : CircleDeg1Map) {r : ℚ}
    (hrot : (r : ℝ) ∈ rotSet F)
    (hmp1 : ∀ (y : ℝ) {m : ℕ}, 1 ≤ m →
      minimalPeriod ((F ^ r.den).addConst (-(r.num : ℝ))) y = m → m = 1) :
    F.mrpProng (r : ℝ) = .fin 1 le_rfl := by
  have hr_eq : (r : ℝ) = (r.num : ℝ) / r.den := by rw [Rat.cast_def]
  refine (F.existsUnique_mrpProng_of_mem_rotSet hrot).unique
    (F.mem_mrpSet_iff_memTail_mrpProng hrot) fun a ↦ ?_
  have h1_in : ((r : ℝ), .fin 1 le_rfl) ∈ mrpSet F := by
    rw [hr_eq, F.mem_mrpSet_fin_rat_iff r.pos r.reduced le_rfl]
    obtain ⟨y, hy⟩ := F.exists_isLiftedCycle_of_mem_rotSet r.pos r.reduced (hr_eq ▸ hrot)
    exact ⟨y, by simpa using hy⟩
  have hfin_eq : ∀ (m : ℕ) (hm : 1 ≤ m), ((r : ℝ), .fin m hm) ∈ mrpSet F → m = 1 :=
    fun m hm hm_in ↦ by
      rw [hr_eq, F.mem_mrpSet_fin_rat_iff r.pos r.reduced hm] at hm_in
      obtain ⟨y, hy⟩ := hm_in
      exact hmp1 y hm ((F.isLiftedCycle_mul_iff_minimalPeriod y r.pos r.reduced hm).mp hy)
  refine ⟨fun ha ↦ ?_, fun ha ↦ F.mem_mrpSet_of_memTail h1_in ha⟩
  cases a with
  | zero => exact ModifiedRotProng.zero_memTail _
  | fin m hm => obtain rfl := hfin_eq m hm ha; exact ModifiedRotProng.memTail_refl _
  | twoPowInfty =>
    have h2 := hfin_eq 2 (by decide) ((mem_mrpSet_twoPowInfty_iff F (r : ℝ)).mp ha 1)
    omega

/-- Rational rigid translation witness: for every $q \in \mathbb{Q}$,
`mrpSet (translate (q : ℝ)) = {((q : ℝ), .zero), ((q : ℝ), .fin 1 le_rfl)}`. -/
theorem mrpSet_translate_rat (q : ℚ) :
    mrpSet (translate (q : ℝ)) = {((q : ℝ), .zero), ((q : ℝ), .fin 1 le_rfl)} := by
  let F : CircleDeg1Map := translate (q : ℝ)
  have hq_eq : (q : ℝ) = (q.num : ℝ) / q.den := by rw [Rat.cast_def]
  have hpow_id : ((F ^ q.den).addConst (-(q.num : ℝ))) = 1 := by
    ext x
    simp only [F, addConst_apply, coe_pow, translate_iterate, coe_one, id_eq]
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    rw [hq_eq, mul_div_cancel₀ _ hden_ne]; ring
  have hprong : F.mrpProng (q : ℝ) = .fin 1 le_rfl :=
    mrpProng_eq_fin_one_of_minimalPeriod_eq_one F (by simp [F, rotSet_translate])
      fun y _ _ hmp ↦ by rw [hpow_id, coe_one, minimalPeriod_id] at hmp; exact hmp.symm
  ext ⟨x, a⟩
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  by_cases hx : x = (q : ℝ)
  · subst hx
    have hrot : (q : ℝ) ∈ rotSet F := by simp [F, rotSet_translate]
    rw [F.mem_mrpSet_iff_memTail_mrpProng hrot a, hprong]
    cases a with
    | zero => simp
    | twoPowInfty => simp [ModifiedRotProng.twoPowInfty_memTail_fin_iff]
    | fin m hm =>
      rw [ModifiedRotProng.fin_memTail_fin_iff hm le_rfl, one_sharkovskiiLe_iff]
      exact ⟨fun hm1 ↦ by subst hm1; exact Or.inr ⟨rfl, rfl⟩,
        fun h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩; · exact ModifiedRotProng.noConfusion h
                   injection h⟩
  · refine iff_of_false (fun hp ↦ hx ?_) (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hx h)
    simpa [F, rotSet_translate] using F.fst_mem_rotSet_of_mem_mrpSet hp

private lemma minimalPeriod_eq_one_of_monotone_disp {g : ℝ → ℝ}
    (hdisp : (∀ x : ℝ, x ≤ g x) ∨ (∀ x : ℝ, g x ≤ x))
    {y : ℝ} {m : ℕ} (hm : 1 ≤ m) (hmp : minimalPeriod g y = m) : m = 1 := by
  have hgm : g^[m] y = y := by have h := iterate_minimalPeriod (f := g) (x := y); rwa [hmp] at h
  have hfix : IsFixedPt g y := by
    rcases hdisp with hle | hge
    · have hiter : ∀ j : ℕ, g y ≤ g^[j + 1] y := fun j ↦ by
        induction j with
        | zero => exact le_rfl
        | succ s ih => rw [iterate_succ_apply']; exact ih.trans (hle _)
      have h := hiter (m - 1); rw [Nat.sub_add_cancel hm, hgm] at h
      exact le_antisymm h (hle y)
    · have hiter : ∀ j : ℕ, g^[j + 1] y ≤ g y := fun j ↦ by
        induction j with
        | zero => exact le_rfl
        | succ s ih => rw [iterate_succ_apply']; exact (hge _).trans ih
      have h := hiter (m - 1); rw [Nat.sub_add_cancel hm, hgm] at h
      exact le_antisymm (hge y) h
  rw [← hmp, minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]

/-- Exact modified rotation set of the non-monotone sine lift $S_1(x) = x + \sin(2\pi x)$:
`mrpSet (sineLift 1) = mrpConvexHull {(-1, .fin 1 le_rfl), (1, .fin 1 le_rfl)}`, realizing all
Sharkovsky prongs on $(-1, 1) \cap \mathbb{Q}$ while restricting both rational endpoints $\pm 1$ to
prong $1$. -/
theorem mrpSet_sineLift_one :
    mrpSet (sineLift 1) = mrpConvexHull {((-1 : ℝ), .fin 1 le_rfl), ((1 : ℝ), .fin 1 le_rfl)} := by
  have hIcc := (sineLift 1).rotSet_eq_Icc.symm.trans rotSet_sineLift_one
  have hle_tau := (sineLift 1).lowerBoundLift_translationNumber_le_upperBoundLift_translationNumber
  have hl_eq : (sineLift 1).lowerBoundLift.translationNumber = -1 := le_antisymm
    ((hIcc.symm ▸ left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)).1)
    ((hIcc ▸ left_mem_Icc.mpr hle_tau).1)
  have hu_eq : (sineLift 1).upperBoundLift.translationNumber = 1 := le_antisymm
    ((hIcc ▸ right_mem_Icc.mpr hle_tau).2)
    ((hIcc.symm ▸ right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)).2)
  have hprong_neg : (sineLift 1).mrpProng ((-1 : ℚ) : ℝ) = .fin 1 le_rfl :=
    mrpProng_eq_fin_one_of_minimalPeriod_eq_one (sineLift 1)
      (by rw [rotSet_sineLift_one]; norm_num) fun y _ hm hmp ↦
        minimalPeriod_eq_one_of_monotone_disp (Or.inl fun x ↦ by
          rw [show (-1 : ℚ).den = 1 from rfl, show (-1 : ℚ).num = -1 from rfl]
          simp only [pow_one, Int.cast_neg, Int.cast_one, neg_neg, addConst_apply,
            sineLift_apply, one_mul]
          linarith [Real.neg_one_le_sin (2 * Real.pi * x)]) hm hmp
  have hprong_pos : (sineLift 1).mrpProng ((1 : ℚ) : ℝ) = .fin 1 le_rfl :=
    mrpProng_eq_fin_one_of_minimalPeriod_eq_one (sineLift 1)
      (by rw [rotSet_sineLift_one]; norm_num) fun y _ hm hmp ↦
        minimalPeriod_eq_one_of_monotone_disp (Or.inr fun x ↦ by
          simp only [Rat.den_one, pow_one, Rat.num_one, Int.cast_one, addConst_apply,
            sineLift_apply, one_mul]
          linarith [Real.sin_le_one (2 * Real.pi * x)]) hm hmp
  simp only [Rat.cast_neg, Rat.cast_one] at hprong_neg hprong_pos
  rw [(sineLift 1).mrpSet_eq_mrpConvexHull, lowerMrpEndpoint_def, upperMrpEndpoint_def,
    hl_eq, hu_eq, hprong_neg, hprong_pos]

end CircleDeg1Map

end Witnesses

end PaperLib.Dynamics
