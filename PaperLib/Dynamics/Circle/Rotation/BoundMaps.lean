module

public import PaperLib.Dynamics.Circle.Rotation.Defs

import PaperLib.Dynamics.Topological.Recurrence

/-!
# Monotone Envelopes, Water-Level Interpolation, and Rotation Intervals

Continuity of the translation number on monotone degree-one lifts, envelope monotonicity and
constancy-locus inclusions, lifted cycles disjoint from the constancy locus, water-level
interpolation, the rotation-interval theorem for continuous degree-one circle map lifts, endpoint
continuity, and concrete witnesses.

## Main results

- `PaperLib.Dynamics.continuousOn_rotNum_monotone`,
  `PaperLib.Dynamics.continuous_translationNumber_monotone`: continuity of the translation number
  on monotone maps in `PaperLib.Dynamics.CircleDeg1Map`.
- `PaperLib.Dynamics.CircleDeg1Map.lowerBoundMap_mono`,
  `PaperLib.Dynamics.CircleDeg1Map.upperBoundMap_mono`,
  `PaperLib.Dynamics.CircleDeg1Map.mem_constancyLocus_lowerBoundMap_of_ne`,
  `PaperLib.Dynamics.CircleDeg1Map.mem_constancyLocus_upperBoundMap_of_ne`,
  `PaperLib.Dynamics.CircleDeg1Map.constancyLocus_subset_inter`: monotonicity and constancy-locus
  properties of $F_\ell$ and $F_u$.
- `PaperLib.Dynamics.CircleDeg1Map.exists_isLiftedCycle_disjoint_constancyLocus`: existence of a
  lifted cycle disjoint from `PaperLib.Dynamics.constancyLocus` at rational translation numbers.
- `PaperLib.Dynamics.CircleDeg1Map.waterLevelMap_zero`,
  `PaperLib.Dynamics.CircleDeg1Map.waterLevelMap_dist`,
  `PaperLib.Dynamics.CircleDeg1Map.lipschitzWith_waterLevelMap`,
  `PaperLib.Dynamics.continuous_waterLevelLift_translationNumber`,
  `PaperLib.Dynamics.CircleDeg1Map.waterLevelMap_eq_of_notMem_constancyLocus`,
  `PaperLib.Dynamics.CircleDeg1Map.constancyLocus_subset_constancyLocus_waterLevelMap`:
  water-level interpolation properties.
- `PaperLib.Dynamics.CircleDeg1Map.rotSet_eq_Icc`,
  `PaperLib.Dynamics.CircleDeg1Map.upperRotSet_eq_Icc`,
  `PaperLib.Dynamics.CircleDeg1Map.lowerRotSet_eq_Icc`: rotation interval theorem
  $\overline{\mathrm{Rot}}(F) = \underline{\mathrm{Rot}}(F) = \mathrm{Rot}(F) =
  [\tau(F_\ell), \tau(F_u)]$.
- `PaperLib.Dynamics.continuous_lowerBoundLift_translationNumber`,
  `PaperLib.Dynamics.continuous_upperBoundLift_translationNumber`,
  `PaperLib.Dynamics.continuous_rotSet_endpoints`: continuity of the rotation interval endpoints on
  $\mathcal{L}_1$.
- Concrete witnesses (`PaperLib.Dynamics.CircleDeg1Map.rotSet_sineLift_one`,
  `PaperLib.Dynamics.CircleDeg1Map.rotSet_sineLift_half`,
  `PaperLib.Dynamics.CircleDeg1Map.exists_isLiftedCycle_flatCollapseLift`).

## References

- R. Ito, *Rotation sets are closed*, Math. Proc. Cambridge Philos. Soc. 89 (1981), 107–111,
  doi:10.1017/s0305004100057984.
- M. Misiurewicz, *Rotation intervals for a class of maps of the real line into itself*, Ergodic
  Theory Dynam. Systems 6 (1986), 117–132, doi:10.1017/s0143385700003321.
- L. Alsedà, J. Llibre, and M. Misiurewicz, *Combinatorial Dynamics and Entropy in Dimension One*,
  2nd ed., Advanced Series in Nonlinear Dynamics 5, World Scientific, 2000, doi:10.1142/4205.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511809187.

## Tags

circle map, degree-one lift, rotation interval, monotone envelope, constancy locus, water-level
interpolation, lifted cycle
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics Filter Function Set
open scoped Topology

section ContinuityOnMonotone

private lemma exists_dist_lt_iterate_zero_lt (F : CircleDeg1Map) :
    ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ G : CircleDeg1Map, dist G F < δ → |G^[n] 0 - F^[n] 0| < ε
  | 0, ε, hε => ⟨1, zero_lt_one, fun _ _ ↦ by simpa using hε⟩
  | n + 1, ε, hε => by
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
      (F.continuous.continuousAt (x := F^[n] 0)) (ε / 2) hε2
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_dist_lt_iterate_zero_lt F n hη_pos
    refine ⟨min δ₀ (ε / 2), lt_min hδ₀_pos hε2, fun G hG ↦ ?_⟩
    have h1 : |G (G^[n] 0) - F (G^[n] 0)| < ε / 2 :=
      (G.abs_sub_le_dist F (G^[n] 0)).trans_lt (lt_of_lt_of_le hG (min_le_right _ _))
    have h2 : |F (G^[n] 0) - F (F^[n] 0)| < ε / 2 := by
      simpa [Real.dist_eq] using hη (by
        simpa [Real.dist_eq] using hδ₀ G (lt_of_lt_of_le hG (min_le_left _ _)))
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (abs_sub_le (G (G^[n] 0)) (F (G^[n] 0)) (F (F^[n] 0))).trans_lt (by linarith)

/-- Continuity of the pointwise rotation number $F \mapsto \rho(F, 0)$ (which equals $\tau(F)$ on
monotone degree-one lifts) on $\{F \in \mathcal{L}_1 \mid \mathrm{Monotone}\, F\}$ with respect to
the sup-norm metric. -/
theorem continuousOn_rotNum_monotone :
    ContinuousOn (fun F : CircleDeg1Map ↦ rotNum F 0) {F : CircleDeg1Map | Monotone F} := by
  rw [Metric.continuousOn_iff]; intro F hF ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
  have hn_pos : 0 < n := by
    by_contra! h0; rw [Nat.le_zero.mp h0, Nat.cast_zero] at hn
    exact absurd (div_pos (by norm_num) hε) (not_lt.mpr hn.le)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_lt_iterate_zero_lt F n zero_lt_one
  refine ⟨δ, hδ_pos, fun G hG hGF ↦ ?_⟩
  let LG := G.toCircleDeg1Lift hG; let LF := F.toCircleDeg1Lift hF
  have hLG_rot : rotNum G 0 = LG.translationNumber := by
    simpa [LG] using CircleDeg1Lift.rotNum_eq_translationNumber LG 0
  have hLF_rot : rotNum F 0 = LF.translationNumber := by
    simpa [LF] using CircleDeg1Lift.rotNum_eq_translationNumber LF 0
  have hLG_bd : |G^[n] 0 - (n : ℝ) * LG.translationNumber| ≤ 1 := by
    simpa [Real.dist_eq, _root_.CircleDeg1Lift.coe_pow, LG] using
      LG.dist_pow_map_zero_mul_translationNumber_le n
  have hLF_bd : |F^[n] 0 - (n : ℝ) * LF.translationNumber| ≤ 1 := by
    simpa [Real.dist_eq, _root_.CircleDeg1Lift.coe_pow, LF] using
      LF.dist_pow_map_zero_mul_translationNumber_le n
  have hmid : |G^[n] 0 - F^[n] 0| < 1 := hδ G hGF
  have hmul : (n : ℝ) * |rotNum G 0 - rotNum F 0| < 3 := by
    rw [hLG_rot, hLF_rot, ← abs_of_pos hn_real, ← abs_mul, mul_sub]
    calc |(n : ℝ) * LG.translationNumber - (n : ℝ) * LF.translationNumber|
        ≤ |(n : ℝ) * LG.translationNumber - G^[n] 0| + |G^[n] 0 - F^[n] 0| +
            |F^[n] 0 - (n : ℝ) * LF.translationNumber| := by
          grw [abs_sub_le _ (G^[n] 0) _, abs_sub_le (G^[n] 0) (F^[n] 0) _]; ring_nf; rfl
      _ < 3 := by
        rw [abs_sub_comm ((n : ℝ) * LG.translationNumber) (G^[n] 0)]
        linarith [hLG_bd, hLF_bd, hmid]
  rw [Real.dist_eq]
  calc |rotNum G 0 - rotNum F 0| < 3 / (n : ℝ) := (lt_div_iff₀' hn_real).mpr hmul
    _ < ε := by rw [div_lt_iff₀ hn_real]; rw [div_lt_iff₀ hε] at hn; linarith

/-- Continuity of `(F.1.toCircleDeg1Lift F.2).translationNumber` on
`{F : CircleDeg1Map // Monotone F}`. -/
theorem continuous_translationNumber_monotone :
    Continuous fun F : {F : CircleDeg1Map // Monotone F} ↦
      (F.1.toCircleDeg1Lift F.2).translationNumber := by
  have heq : (fun F : {F : CircleDeg1Map // Monotone F} ↦
      (F.1.toCircleDeg1Lift F.2).translationNumber) =
      fun F : {F : CircleDeg1Map // Monotone F} ↦ rotNum F.1 0 :=
    funext fun F ↦ by
      simpa [CircleDeg1Map.coe_toCircleDeg1Lift] using
        (CircleDeg1Lift.rotNum_eq_translationNumber (F.1.toCircleDeg1Lift F.2) 0).symm
  rw [heq]
  exact continuousOn_iff_continuous_domRestrict.mp continuousOn_rotNum_monotone

end ContinuityOnMonotone

section EnvelopeProperties

namespace CircleDeg1Map

/-- Monotonicity of the lower monotone envelope operator $F \mapsto F_\ell$. -/
theorem lowerBoundMap_mono : Monotone (lowerBoundMap : CircleDeg1Map → CircleDeg1Map) :=
  fun F G hFG x ↦ (le_lowerBoundMap_iff G (x := x)).mpr fun y hy ↦
    (F.lowerBoundMap_le hy).trans (hFG y)

/-- Monotonicity of the upper monotone envelope operator $F \mapsto F_u$. -/
theorem upperBoundMap_mono : Monotone (upperBoundMap : CircleDeg1Map → CircleDeg1Map) :=
  fun F G hFG x ↦ (upperBoundMap_le_iff F (x := x)).mpr fun y hy ↦
    (hFG y).trans (G.le_upperBoundMap hy)

/-- Joint monotonicity of both monotone envelopes: $F \le G \implies F_\ell \le G_\ell \land
F_u \le G_u$. -/
theorem boundMaps_mono {F G : CircleDeg1Map} (hFG : F ≤ G) :
    lowerBoundMap F ≤ lowerBoundMap G ∧ upperBoundMap F ≤ upperBoundMap G :=
  ⟨lowerBoundMap_mono hFG, upperBoundMap_mono hFG⟩

/-- Whenever $F_\ell(x) \neq F(x)$, $x$ lies in the open constancy locus $C(F_\ell)$. -/
theorem mem_constancyLocus_lowerBoundMap_of_ne {F : CircleDeg1Map} {x : ℝ}
    (hne : lowerBoundMap F x ≠ F x) : x ∈ constancyLocus (lowerBoundMap F) := by
  have hlt : lowerBoundMap F x < F x := lt_of_le_of_ne (F.lowerBoundMap_le_coe x) hne
  set m : ℝ := (lowerBoundMap F x + F x) / 2
  have hm_eq : m = (lowerBoundMap F x + F x) / 2 := rfl
  have hm1 : lowerBoundMap F x < m := by linarith
  have hm2 : m < F x := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (F.continuous.continuousAt (x := x)) (F x - m) (sub_pos.mpr hm2)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    ((continuous_lowerBoundMap F).continuousAt (x := x)) (m - lowerBoundMap F x)
    (sub_pos.mpr hm1)
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hFb : lowerBoundMap F (x + δ) < m := by
    have hd : dist (lowerBoundMap F (x + δ)) (lowerBoundMap F x) < m - lowerBoundMap F x :=
      hδ₂ (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  refine (mem_constancyLocus_iff _ _).mpr ⟨x - δ, x + δ, ⟨by linarith, by linarith⟩, ?_⟩
  have hconst : ∀ u ∈ Ioo (x - δ) (x + δ), lowerBoundMap F u = lowerBoundMap F (x + δ) := by
    intro u hu
    refine le_antisymm (monotone_lowerBoundMap F hu.2.le)
      ((le_lowerBoundMap_iff F).mpr fun y hy ↦ ?_)
    rcases le_or_gt (x + δ) y with hby | hyb
    · exact F.lowerBoundMap_le hby
    · have hlt1 : δ < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
      have hy_dist : dist y x < δ₁ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1]
      have hFy := hδ₁ hy_dist
      rw [Real.dist_eq] at hFy
      linarith [(abs_lt.mp hFy).1]
  intro u hu v hv
  exact (hconst u hu).trans (hconst v hv).symm

/-- Outside `constancyLocus (lowerBoundMap F)`, $F_\ell$ agrees with $F$. -/
theorem lowerBoundMap_eq_of_notMem_constancyLocus {F : CircleDeg1Map} {x : ℝ}
    (hx : x ∉ constancyLocus (lowerBoundMap F)) : lowerBoundMap F x = F x :=
  not_ne_iff.mp fun hne ↦ hx (F.mem_constancyLocus_lowerBoundMap_of_ne hne)

private lemma upperBoundMap_eq_neg_lowerBoundMap_negLift (F : CircleDeg1Map) (x : ℝ) :
    upperBoundMap F x = -lowerBoundMap F.negLift (-x) := by
  refine eq_of_forall_ge_iff fun a ↦ ?_
  rw [upperBoundMap_le_iff, neg_le, le_lowerBoundMap_iff]
  refine ⟨fun h y hy ↦ by simpa [negLift_apply] using neg_le_neg (h (-y) (by linarith)),
    fun h y hy ↦ ?_⟩
  have := h (-y) (by linarith)
  simp only [negLift_apply, neg_neg] at this; linarith

private lemma mem_constancyLocus_of_neg {G H : ℝ → ℝ} (hGH : ∀ y : ℝ, H y = -G (-y))
    {x : ℝ} (hx : -x ∈ constancyLocus G) : x ∈ constancyLocus H := by
  obtain ⟨a, b, hxab, hc⟩ := (mem_constancyLocus_iff G (-x)).mp hx
  refine (mem_constancyLocus_iff H x).mpr ⟨-b, -a, ⟨by linarith [hxab.2], by linarith [hxab.1]⟩,
    fun y hy z hz ↦ ?_⟩
  rw [hGH y, hGH z, hc (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (-z)
    ⟨by linarith [hz.2], by linarith [hz.1]⟩]

/-- Whenever $F_u(x) \neq F(x)$, $x$ lies in the open constancy locus $C(F_u)$. -/
theorem mem_constancyLocus_upperBoundMap_of_ne {F : CircleDeg1Map} {x : ℝ}
    (hne : upperBoundMap F x ≠ F x) : x ∈ constancyLocus (upperBoundMap F) := by
  have hne' : lowerBoundMap F.negLift (-x) ≠ F.negLift (-x) := fun heq ↦ hne (by
    rw [upperBoundMap_eq_neg_lowerBoundMap_negLift, heq, negLift_apply, neg_neg, neg_neg])
  exact mem_constancyLocus_of_neg (upperBoundMap_eq_neg_lowerBoundMap_negLift F)
    (F.negLift.mem_constancyLocus_lowerBoundMap_of_ne hne')

/-- Outside `constancyLocus (upperBoundMap F)`, $F_u$ agrees with $F$. -/
theorem upperBoundMap_eq_of_notMem_constancyLocus {F : CircleDeg1Map} {x : ℝ}
    (hx : x ∉ constancyLocus (upperBoundMap F)) : upperBoundMap F x = F x :=
  not_ne_iff.mp fun hne ↦ hx (F.mem_constancyLocus_upperBoundMap_of_ne hne)

/-- Inclusion $C(F) \subseteq C(F_\ell)$ for every $F \in \mathcal{L}_1$. -/
theorem constancyLocus_subset_constancyLocus_lowerBoundMap (F : CircleDeg1Map) :
    constancyLocus F ⊆ constancyLocus (lowerBoundMap F) := by
  intro x hx
  obtain ⟨a, b, hxab, hc⟩ := (mem_constancyLocus_iff F x).mp hx
  have hcl : Icc a b ⊆ F ⁻¹' {F x} := by
    rw [← closure_Ioo (by linarith [hxab.1, hxab.2] : a ≠ b)]
    exact closure_minimal (fun y hy ↦ hc y hy x hxab) (isClosed_singleton.preimage F.continuous)
  have hFb : F b = F x := hcl ⟨(hxab.1.trans hxab.2).le, le_rfl⟩
  refine (mem_constancyLocus_iff _ _).mpr ⟨a, b, hxab, ?_⟩
  have hconst : ∀ u ∈ Ioo a b, lowerBoundMap F u = lowerBoundMap F b := fun u hu ↦ by
    refine le_antisymm (monotone_lowerBoundMap F hu.2.le)
      ((le_lowerBoundMap_iff F).mpr fun y hy ↦ ?_)
    rcases le_or_gt b y with hby | hyb
    · exact F.lowerBoundMap_le hby
    · rw [(hc y ⟨hu.1.trans_le hy, hyb⟩ x hxab).trans hFb.symm]
      exact F.lowerBoundMap_le_coe b
  intro u hu v hv
  exact (hconst u hu).trans (hconst v hv).symm

/-- Inclusion $C(F) \subseteq C(F_u)$ for every $F \in \mathcal{L}_1$. -/
theorem constancyLocus_subset_constancyLocus_upperBoundMap (F : CircleDeg1Map) :
    constancyLocus F ⊆ constancyLocus (upperBoundMap F) := fun x hx ↦
  mem_constancyLocus_of_neg (upperBoundMap_eq_neg_lowerBoundMap_negLift F)
    (F.negLift.constancyLocus_subset_constancyLocus_lowerBoundMap (mem_constancyLocus_of_neg
      (G := F) (H := F.negLift) F.negLift_apply (by simpa using hx)))

/-- Inclusion $C(F) \subseteq C(F_\ell) \cap C(F_u)$ for every $F \in \mathcal{L}_1$. -/
theorem constancyLocus_subset_inter (F : CircleDeg1Map) :
    constancyLocus F ⊆ constancyLocus (lowerBoundMap F) ∩ constancyLocus (upperBoundMap F) :=
  subset_inter F.constancyLocus_subset_constancyLocus_lowerBoundMap
    F.constancyLocus_subset_constancyLocus_upperBoundMap

end CircleDeg1Map

end EnvelopeProperties

section CycleDisjointConstancy

/-- Periodicity of `constancyLocus G` under integer shifts when $G(x + 1) = G(x) + 1$. -/
theorem mem_constancyLocus_add_int_iff {G : ℝ → ℝ} (hG : ∀ x : ℝ, G (x + 1) = G x + 1)
    (x : ℝ) (m : ℤ) : x + m ∈ constancyLocus G ↔ x ∈ constancyLocus G := by
  have hG_int : ∀ y : ℝ, ∀ k : ℤ, G (y + k) = G y + k := fun y k ↦ by
    induction k using Int.induction_on generalizing y with
    | zero => simp
    | succ r ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hG, ih]; ring
    | pred r ih =>
      have h1 := hG (y + ((-(r : ℤ) - 1 : ℤ) : ℝ))
      have h2 : y + ((-(r : ℤ) - 1 : ℤ) : ℝ) + 1 = y + ((-(r : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h2, ih] at h1; push_cast at h1 ⊢; linarith
  have hdir : ∀ y : ℝ, ∀ k : ℤ, y + k ∈ constancyLocus G → y ∈ constancyLocus G := by
    intro y k hy
    obtain ⟨a, b, hyab, hc⟩ := (mem_constancyLocus_iff G (y + k)).mp hy
    refine (mem_constancyLocus_iff G y).mpr ⟨a - k, b - k, ⟨by linarith [hyab.1],
      by linarith [hyab.2]⟩, fun u hu v hv ↦ ?_⟩
    have heq := hc (u + k) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      (v + k) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [hG_int u k, hG_int v k] at heq; linarith
  exact ⟨hdir x m, fun hx ↦ hdir (x + m) (-m) (by simpa using hx)⟩

private lemma exists_eq_add_int_notMem_constancyLocus_of_lt (G : CircleDeg1Map) (k : ℤ)
    {y z : ℝ} (hy : G y = y + k) (hz : z + k < G z) :
    ∃ x : ℝ, G x = x + k ∧ x ∉ constancyLocus G := by
  obtain ⟨m, hm⟩ := exists_int_lt (z - y)
  let y₁ : ℝ := y + m
  have hy₁_lt : y₁ < z := by dsimp [y₁]; linarith
  have hy₁_eq : G y₁ = y₁ + k := by dsimp [y₁]; rw [G.map_add_int]; linarith
  let S : Set ℝ := {x ∈ Icc y₁ z | G x = x + k}
  have hSne : S.Nonempty := ⟨y₁, ⟨le_rfl, hy₁_lt.le⟩, hy₁_eq⟩
  have hScl : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq G.continuous (continuous_id.add continuous_const))
  have hSbdd : BddAbove S := ⟨z, fun _ hx ↦ hx.1.2⟩
  let x₀ : ℝ := sSup S
  have hx₀_mem : x₀ ∈ S := hScl.csSup_mem hSne hSbdd
  have hx₀_lt : x₀ < z := lt_of_le_of_ne hx₀_mem.1.2 fun heq ↦ by
    have := hx₀_mem.2; rw [heq] at this; linarith
  have hgt : ∀ t ∈ Ioc x₀ z, t + k < G t := fun t ht ↦ by
    have ht_ne : G t ≠ t + k := fun heq ↦
      (le_csSup hSbdd ⟨⟨hx₀_mem.1.1.trans ht.1.le, ht.2⟩, heq⟩).not_gt ht.1
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt'
    · exfalso
      let f : ℝ → ℝ := fun u ↦ G u - (u + k)
      have hzero : (0 : ℝ) ∈ Icc (f t) (f z) := ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc ht.2
        (G.continuous.sub (continuous_id.add continuous_const)).continuousOn hzero
      have hw_mem : w ∈ S := ⟨⟨hx₀_mem.1.1.trans (ht.1.le.trans hw.1), hw.2⟩, by
        dsimp [f] at hw0; linarith⟩
      exact (le_csSup hSbdd hw_mem).not_gt (ht.1.trans_le hw.1)
    · exact hgt'
  refine ⟨x₀, hx₀_mem.2, fun hcon ↦ ?_⟩
  obtain ⟨a, b, hx₀ab, hc⟩ := (mem_constancyLocus_iff G x₀).mp hcon
  let t : ℝ := (x₀ + min b z) / 2
  have hlt_min : x₀ < min b z := lt_min hx₀ab.2 hx₀_lt
  have ht_mem : t ∈ Ioo a b :=
    ⟨by dsimp [t]; linarith [hx₀ab.1, hlt_min], by dsimp [t]; linarith [min_le_left b z, hlt_min]⟩
  have ht_Ioc : t ∈ Ioc x₀ z :=
    ⟨by dsimp [t]; linarith [hlt_min], by dsimp [t]; linarith [min_le_right b z, hlt_min]⟩
  linarith [hgt t ht_Ioc, hc t ht_mem x₀ hx₀ab, hx₀_mem.2, ht_Ioc.1]

private lemma exists_eq_add_int_notMem_constancyLocus (G : CircleDeg1Map) (k : ℤ)
    (hZ : ∃ y : ℝ, G y = y + k) : ∃ x : ℝ, G x = x + k ∧ x ∉ constancyLocus G := by
  obtain ⟨y, hy⟩ := hZ
  by_cases hpos : ∃ z : ℝ, z + k < G z
  · exact exists_eq_add_int_notMem_constancyLocus_of_lt G k hy hpos.choose_spec
  · push Not at hpos
    by_cases hneg : ∃ z : ℝ, G z < z + k
    · obtain ⟨z, hz⟩ := hneg
      have hy' : G.negLift (-y) = -y + (-k : ℤ) := by
        rw [CircleDeg1Map.negLift_apply, neg_neg, hy]; push_cast; ring
      have hz' : -z + (-k : ℤ) < G.negLift (-z) := by
        rw [CircleDeg1Map.negLift_apply, neg_neg]; push_cast; linarith
      obtain ⟨x', hx', hx'_ncon⟩ :=
        exists_eq_add_int_notMem_constancyLocus_of_lt G.negLift (-k) hy' hz'
      refine ⟨-x', ?_, fun hcon ↦ hx'_ncon (CircleDeg1Map.mem_constancyLocus_of_neg
        (G := G) (H := G.negLift) G.negLift_apply (by simpa using hcon))⟩
      have h := congrArg Neg.neg hx'
      rw [CircleDeg1Map.negLift_apply, neg_neg] at h; push_cast at h; linarith
    · push Not at hneg
      have hall : ∀ x : ℝ, G x = x + k := fun x ↦ le_antisymm (hpos x) (hneg x)
      refine ⟨0, hall 0, fun hcon ↦ ?_⟩
      obtain ⟨a, b, h0ab, hc⟩ := (mem_constancyLocus_iff G 0).mp hcon
      have heq := hc (b / 2) ⟨by linarith [h0ab.1, h0ab.2], by linarith [h0ab.2]⟩ 0 h0ab
      rw [hall (b / 2), hall 0] at heq; linarith [h0ab.2]

private lemma iterate_add_int_of_map_add_one (F : CircleDeg1Map) (r : ℕ) (x : ℝ) (m : ℤ) :
    F^[r] (x + m) = F^[r] x + m := by
  induction r with | zero => simp | succ s ih => simp [iterate_succ_apply', ih]

private lemma iterate_mul_add_int (F : CircleDeg1Map) {x : ℝ} {n : ℕ} {k : ℤ}
    (hFn : F^[n] x = x + k) (q : ℕ) : F^[q * n] x = x + ((q : ℤ) * k : ℤ) := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm (m * n) n, iterate_add_apply, ih,
      iterate_add_int_of_map_add_one, hFn]; push_cast; ring

private lemma iterate_notMem_constancyLocus_of_notMem_pow {F : CircleDeg1Map} {x : ℝ} {n : ℕ}
    {k : ℤ} (hn : 0 < n) (hFn : F^[n] x = x + k) (hx : x ∉ constancyLocus (F ^ n : CircleDeg1Map))
    (j : ℕ) : F^[j] x ∉ constancyLocus F := by
  set q : ℕ := j / n; set r : ℕ := j % n
  have hqr : q * n + r = j := by rw [mul_comm]; exact Nat.div_add_mod j n
  have hr_lt : r < n := Nat.mod_lt j hn
  have hFj : F^[j] x = F^[r] x + ((q : ℤ) * k : ℤ) := by
    rw [← hqr, add_comm (q * n) r, iterate_add_apply, iterate_mul_add_int F hFn q,
      iterate_add_int_of_map_add_one]
  rw [hFj, mem_constancyLocus_add_int_iff F.map_add_one]
  intro hr_con
  obtain ⟨a, b, hrab, hc⟩ := (mem_constancyLocus_iff F (F^[r] x)).mp hr_con
  obtain ⟨u, v, hxuv, hmap⟩ :
      ∃ u v : ℝ, x ∈ Ioo u v ∧ ∀ y ∈ Ioo u v, F^[r] y ∈ Ioo a b := by
    obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_Ioo.preimage (F.continuous.iterate r)) x hrab
    refine ⟨x - δ, x + δ, ⟨by linarith, by linarith⟩, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  apply hx
  refine (mem_constancyLocus_iff (F ^ n : CircleDeg1Map) x).mpr ⟨u, v, hxuv, fun y hy z hz ↦ ?_⟩
  have hsplit : n = (n - (r + 1)) + (r + 1) := by omega
  have hstep : F^[r + 1] y = F^[r + 1] z := by
    rw [iterate_succ_apply', iterate_succ_apply', hc (F^[r] y) (hmap y hy) (F^[r] z) (hmap z hz)]
  simp only [CircleDeg1Map.coe_pow]
  conv_lhs => rw [hsplit, iterate_add_apply]
  conv_rhs => rw [hsplit, iterate_add_apply]
  rw [hstep]

namespace CircleDeg1Map

/-- **Cycle disjoint from the constancy locus**: if $F \in \mathcal{L}_1$ is monotone with
translation number $\tau(F) = k / n$ where $n > 0$ and $\gcd(|k|, n) = 1$, then $F$ admits a
lifted cycle $(n, k)$ at some $x \in \mathbb{R}$ whose entire lifted orbit
$\{F^j(x) + m : j \in \mathbb{N},\, m \in \mathbb{Z}\}$ avoids `constancyLocus F`. -/
theorem exists_isLiftedCycle_disjoint_constancyLocus (F : CircleDeg1Map) (hmono : Monotone F)
    {k : ℤ} {n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime k.natAbs n)
    (htau : (F.toCircleDeg1Lift hmono).translationNumber = (k : ℝ) / n) :
    ∃ x : ℝ, IsLiftedCycle F x n k ∧ ∀ j : ℕ, ∀ m : ℤ, F^[j] x + m ∉ constancyLocus F := by
  let L := F.toCircleDeg1Lift hmono
  have hL_cont : Continuous L := by simpa [L] using F.continuous
  have hex : ∃ y : ℝ, (F ^ n) y = y + k := by
    obtain ⟨y, hy⟩ := (L.translationNumber_eq_rat_iff hL_cont hn).mp htau
    exact ⟨y, by simpa [CircleDeg1Map.coe_pow, _root_.CircleDeg1Lift.coe_pow, L] using hy⟩
  obtain ⟨x, hxFn, hx_ncon⟩ := exists_eq_add_int_notMem_constancyLocus (F ^ n) k hex
  have hxFn' : F^[n] x = x + k := by simpa [CircleDeg1Map.coe_pow] using hxFn
  have hcyc : IsLiftedCycle F x n k := (isLiftedCycle_iff F x n k).mpr <| by
    refine ⟨hn, hxFn', fun d hd hdn m hdm ↦ ?_⟩
    have htau_eq := L.translationNumber_of_map_pow_eq_add_int
      (by simpa [_root_.CircleDeg1Lift.coe_pow, L] using hdm) hd
    have hrat_eq : (k : ℝ) / n = (m : ℝ) / d := htau.symm.trans htau_eq
    have hmul : k * (d : ℤ) = (n : ℤ) * m := Int.cast_injective (α := ℝ) (by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne', Nat.cast_ne_zero.mpr hd.ne'] at hrat_eq
      linarith)
    have hdvd : n ∣ k.natAbs * d := by
      rw [← Int.natAbs_natCast d, ← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp ⟨m, hmul⟩
    exact absurd (Nat.le_of_dvd hd (hcop.symm.dvd_of_dvd_mul_left hdvd)) (not_le_of_gt hdn)
  refine ⟨x, hcyc, fun j m ↦ ?_⟩
  rw [mem_constancyLocus_add_int_iff F.map_add_one]
  exact iterate_notMem_constancyLocus_of_notMem_pow hn hxFn' hx_ncon j

end CircleDeg1Map

end CycleDisjointConstancy

section WaterLevelProperties

namespace CircleDeg1Map

/-- At height $\mu = 0$, the water-level map $F_0$ equals the lower monotone envelope $F_\ell$. -/
@[simp, grind =] theorem waterLevelMap_zero (F : CircleDeg1Map) :
    waterLevelMap F 0 = lowerBoundMap F := by
  rw [F.waterLevelMap_eq_lowerBoundMap_addConst_of_nonpos le_rfl]; ext x; simp

/-- At height $\lambda = d_\infty(F, F_\ell)$, the water-level map $F_\lambda$ equals the upper
monotone envelope $F_u$. -/
@[simp, grind =] theorem waterLevelMap_dist (F : CircleDeg1Map) :
    waterLevelMap F (dist F (lowerBoundMap F)) = upperBoundMap F :=
  F.waterLevelMap_eq_upperBoundMap_of_dist_le le_rfl

/-- At height $\mu = 0$, `F.waterLevelLift 0` equals `F.lowerBoundLift`. -/
@[simp, grind =] lemma waterLevelLift_zero (F : CircleDeg1Map) :
    F.waterLevelLift 0 = F.lowerBoundLift := by ext x; simp

/-- At height $\lambda = d_\infty(F, F_\ell)$, `F.waterLevelLift λ` equals `F.upperBoundLift`. -/
@[simp, grind =] lemma waterLevelLift_dist (F : CircleDeg1Map) :
    F.waterLevelLift (dist F (lowerBoundMap F)) = F.upperBoundLift := by ext x; simp

/-- The water-level map parameter $\mu \mapsto F_\mu$ is $1$-Lipschitz in the sup-norm metric. -/
theorem lipschitzWith_waterLevelMap (F : CircleDeg1Map) : LipschitzWith 1 (waterLevelMap F) :=
  LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ by
    simpa [NNReal.coe_one, one_mul, Real.dist_eq] using F.dist_waterLevelMap_le μ₁ μ₂

/-- Outside `constancyLocus (waterLevelMap F μ)` (for $\mu \ge 0$), $F_\mu$ coincides with $F$. -/
theorem waterLevelMap_eq_of_notMem_constancyLocus {F : CircleDeg1Map} {μ : ℝ} (hμ : 0 ≤ μ)
    {x : ℝ} (hx : x ∉ constancyLocus (waterLevelMap F μ)) : waterLevelMap F μ x = F x := by
  let H : CircleDeg1Map := F ⊓ (lowerBoundMap F).addConst μ
  have hH_eq : waterLevelMap F μ = upperBoundMap H := F.waterLevelMap_def μ
  have hxH : x ∉ constancyLocus (upperBoundMap H) := by rwa [← hH_eq]
  have hstep : upperBoundMap H x = H x := H.upperBoundMap_eq_of_notMem_constancyLocus hxH
  rw [hH_eq, hstep, inf_apply, addConst_apply]
  refine min_eq_left ?_
  by_contra! hlt
  have hl_ne : lowerBoundMap F x ≠ F x := by linarith
  have hx_l : x ∈ constancyLocus (lowerBoundMap F) := F.mem_constancyLocus_lowerBoundMap_of_ne hl_ne
  obtain ⟨a₁, b₁, hx₁, hc₁⟩ := (mem_constancyLocus_iff (lowerBoundMap F) x).mp hx_l
  have hopen : IsOpen {y : ℝ | lowerBoundMap F y + μ < F y} :=
    isOpen_lt ((continuous_lowerBoundMap F).add continuous_const) F.continuous
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen x hlt
  let a : ℝ := max a₁ (x - δ); let b : ℝ := min b₁ (x + δ)
  have hxab : x ∈ Ioo a b := ⟨max_lt hx₁.1 (by linarith), lt_min hx₁.2 (by linarith)⟩
  have hH_const : x ∈ constancyLocus H := by
    refine (mem_constancyLocus_iff H x).mpr ⟨a, b, hxab, fun y hy z hz ↦ ?_⟩
    have hball_of : ∀ w ∈ Ioo a b, lowerBoundMap F w + μ < F w := fun w hw ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hw.1, le_max_right a₁ (x - δ)],
        by linarith [hw.2, min_le_right b₁ (x + δ)]⟩)
    have heq_l : lowerBoundMap F y = lowerBoundMap F z :=
      hc₁ y ⟨(le_max_left a₁ (x - δ)).trans_lt hy.1, hy.2.trans_le (min_le_left b₁ (x + δ))⟩
        z ⟨(le_max_left a₁ (x - δ)).trans_lt hz.1, hz.2.trans_le (min_le_left b₁ (x + δ))⟩
    simp only [H, inf_apply, addConst_apply, min_eq_right (hball_of y hy).le,
      min_eq_right (hball_of z hz).le]
    rw [heq_l]
  exact hxH (H.constancyLocus_subset_constancyLocus_upperBoundMap hH_const)

/-- For every $\mu \in \mathbb{R}$, $C(F) \subseteq C(F_\mu)$. -/
theorem constancyLocus_subset_constancyLocus_waterLevelMap (F : CircleDeg1Map) (μ : ℝ) :
    constancyLocus F ⊆ constancyLocus (waterLevelMap F μ) := by
  intro x hx
  obtain ⟨a₁, b₁, hx₁, hc₁⟩ := (mem_constancyLocus_iff F x).mp hx
  obtain ⟨a₂, b₂, hx₂, hc₂⟩ := (mem_constancyLocus_iff (lowerBoundMap F) x).mp
    (F.constancyLocus_subset_constancyLocus_lowerBoundMap hx)
  let H : CircleDeg1Map := F ⊓ (lowerBoundMap F).addConst μ
  have hxH : x ∈ constancyLocus H := by
    refine (mem_constancyLocus_iff H x).mpr
      ⟨max a₁ a₂, min b₁ b₂, ⟨max_lt hx₁.1 hx₂.1, lt_min hx₁.2 hx₂.2⟩, fun y hy z hz ↦ ?_⟩
    have heqF : F y = F z := hc₁ y ⟨(le_max_left a₁ a₂).trans_lt hy.1,
      hy.2.trans_le (min_le_left b₁ b₂)⟩ z ⟨(le_max_left a₁ a₂).trans_lt hz.1,
      hz.2.trans_le (min_le_left b₁ b₂)⟩
    have heql : lowerBoundMap F y = lowerBoundMap F z := hc₂ y
      ⟨(le_max_right a₁ a₂).trans_lt hy.1, hy.2.trans_le (min_le_right b₁ b₂)⟩
      z ⟨(le_max_right a₁ a₂).trans_lt hz.1, hz.2.trans_le (min_le_right b₁ b₂)⟩
    simp only [H, inf_apply, addConst_apply, heqF, heql]
  rw [waterLevelMap_def]
  exact H.constancyLocus_subset_constancyLocus_upperBoundMap hxH

end CircleDeg1Map

/-- Continuity of $\mu \mapsto \tau(F_\mu)$ on $\mathbb{R}$ for any $F \in \mathcal{L}_1$. -/
theorem continuous_waterLevelLift_translationNumber (F : CircleDeg1Map) :
    Continuous fun μ : ℝ ↦ (F.waterLevelLift μ).translationNumber := by
  have heq : (fun μ : ℝ ↦ (F.waterLevelLift μ).translationNumber) =
      (fun G : CircleDeg1Map ↦ rotNum G 0) ∘ F.waterLevelMap :=
    funext fun μ ↦ by simpa [CircleDeg1Map.coe_waterLevelLift] using
      (CircleDeg1Lift.rotNum_eq_translationNumber (F.waterLevelLift μ) 0).symm
  rw [heq]
  exact continuousOn_rotNum_monotone.comp_continuous F.lipschitzWith_waterLevelMap.continuous
    F.monotone_waterLevelMap

end WaterLevelProperties

section RotationIntervalTheorem

private lemma isOpen_image_coe_Ioo (a b : ℝ) :
    IsOpen (((↑) : ℝ → UnitAddCircle) '' Ioo a b) := by
  rw [← (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).isOpen_preimage]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Ioo a b) =
      ⋃ k : ℤ, Ioo (a + k) (b + k) := by
    ext t
    simp only [mem_preimage, mem_image, mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨y, ⟨hay, hyb⟩, hy⟩
      obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y t).mp hy
      exact ⟨-k, by push_cast; linarith, by push_cast; linarith⟩
    · rintro ⟨k, hlt1, hlt2⟩
      refine ⟨t - k, ⟨by linarith, by linarith⟩, ?_⟩
      exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (t - k) t).mpr ⟨-k, by push_cast; ring⟩
  rw [hpre]
  exact isOpen_iUnion fun _ ↦ isOpen_Ioo

private lemma notMem_constancyLocus_of_mem_isMinimalSubset {G : CircleDeg1Map}
    {M : Set UnitAddCircle} (hM : IsMinimalSubset G.toCircle M)
    (hper : periodicPts G.toCircle = ∅) {x : ℝ} (hxM : (x : UnitAddCircle) ∈ M) :
    x ∉ constancyLocus G := by
  intro hx_con
  obtain ⟨a, b, hxab, hc⟩ := (mem_constancyLocus_iff G x).mp hx_con
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo a b
  let w₀ : UnitAddCircle := (G x : UnitAddCircle)
  have hconst_U : ∀ z ∈ U, G.toCircle z = w₀ := by
    rintro z ⟨y, hyab, rfl⟩; rw [G.toCircle_coe, hc y hyab x hxab]
  have hw₀M : w₀ ∈ M := by simpa [w₀, G.toCircle_coe] using hM.mapsTo hxM
  have hx_cl : (x : UnitAddCircle) ∈ closure (Set.range fun n : ℕ ↦ G.toCircle^[n] w₀) :=
    (hM.closure_orbit_eq G.continuous_toCircle hw₀M).symm ▸ hxM
  obtain ⟨_, hkU, ⟨k, rfl⟩⟩ := mem_closure_iff.mp hx_cl U (isOpen_image_coe_Ioo a b) ⟨x, hxab, rfl⟩
  have hp_per : G.toCircle^[k] w₀ ∈ periodicPts G.toCircle :=
    ⟨k + 1, Nat.succ_pos k, by change G.toCircle^[k + 1] _ = _; rw [iterate_succ_apply,
      hconst_U _ hkU]⟩
  rw [hper] at hp_per; exact hp_per

namespace CircleDeg1Map

private lemma exists_forall_iterate_notMem_constancyLocus_waterLevel (F : CircleDeg1Map) {α : ℝ}
    (hα : α ∈ Icc F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber) :
    ∃ (μ : ℝ) (x : ℝ), μ ∈ Icc 0 (dist F (lowerBoundMap F)) ∧
      (F.waterLevelLift μ).translationNumber = α ∧
      ∀ n : ℕ, (waterLevelMap F μ)^[n] x ∉ constancyLocus (waterLevelMap F μ) := by
  have hα' : α ∈ Icc (F.waterLevelLift 0).translationNumber
      (F.waterLevelLift (dist F (lowerBoundMap F))).translationNumber := by
    simpa [waterLevelLift_zero, waterLevelLift_dist] using hα
  obtain ⟨μ, hμ, hμ_eq⟩ := intermediate_value_Icc dist_nonneg
    (continuous_waterLevelLift_translationNumber F).continuousOn hα'
  let G : CircleDeg1Map := waterLevelMap F μ
  have hG_mono : Monotone G := monotone_waterLevelMap F μ
  have hGL_eq : F.waterLevelLift μ = G.toCircleDeg1Lift hG_mono := by ext y; simp [G]
  have hG_tau : (G.toCircleDeg1Lift hG_mono).translationNumber = α := hGL_eq ▸ hμ_eq
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = α
  · obtain ⟨r, rfl⟩ := hrat
    obtain ⟨x, _, hx_disj⟩ := G.exists_isLiftedCycle_disjoint_constancyLocus hG_mono r.pos r.reduced
      (by simpa [Rat.cast_def] using hG_tau)
    exact ⟨μ, x, hμ, hμ_eq, fun n ↦ by simpa only [Int.cast_zero, add_zero] using hx_disj n 0⟩
  · have hirr : Irrational α := hrat
    let GL : CircleDeg1Lift := G.toCircleDeg1Lift hG_mono
    have hGL_cont : Continuous GL := by simpa [GL] using G.continuous
    have hGL_toCircle : GL.toCircle = G.toCircle := by
      ext z; induction z using QuotientAddGroup.induction_on with | H y =>
      rw [GL.toCircle_coe, G.toCircle_coe]; simp [GL]
    have hper : periodicPts G.toCircle = ∅ := by
      by_contra hne
      obtain ⟨m, n, _, hrat'⟩ :=
        (GL.periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber hGL_cont).mp
          (by rw [hGL_toCircle]; exact Set.nonempty_iff_ne_empty.mpr hne)
      exact hirr ⟨(m : ℚ) / n, by push_cast; exact hrat'.symm.trans hG_tau⟩
    obtain ⟨M, hM⟩ := exists_isMinimalSubset_univ G.toCircle
    obtain ⟨z₀, hz₀⟩ := hM.nonempty; obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
    refine ⟨μ, x₀, hμ, hμ_eq, fun n ↦ notMem_constancyLocus_of_mem_isMinimalSubset hM hper ?_⟩
    rw [← G.toCircle_iterate_coe]; exact hM.mapsTo.iterate n hz₀

/-- Every $\alpha \in [\tau(F_\ell), \tau(F_u)]$ belongs to `rotSet F`. -/
theorem Icc_subset_rotSet (F : CircleDeg1Map) :
    Icc F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber ⊆ rotSet F := by
  intro α hα
  obtain ⟨μ, x, hμ, hτ, hnot⟩ :=
    F.exists_forall_iterate_notMem_constancyLocus_waterLevel hα
  have hiter : ∀ n : ℕ, F^[n] x = (waterLevelMap F μ)^[n] x := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact (F.waterLevelMap_eq_of_notMem_constancyLocus hμ.1 (hnot k)).symm
  have htend : Tendsto (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) atTop (𝓝 α) := by
    have ht := ((F.waterLevelLift μ).tendsto_translationNumber x).congr fun n ↦ by
      rw [_root_.CircleDeg1Lift.coe_pow, coe_waterLevelLift, ← hiter n]
    rwa [hτ] at ht
  exact (mem_rotSet_iff F α).mpr
    ⟨x, (hasRotNum_of_tendsto htend).1, (hasRotNum_of_tendsto htend).2⟩

private lemma rotNums_between (F : CircleDeg1Map) (x : ℝ) :
    F.lowerBoundLift.translationNumber ≤ lowerRotNum F x ∧
      lowerRotNum F x ≤ upperRotNum F x ∧
      upperRotNum F x ≤ F.upperBoundLift.translationNumber :=
  ⟨F.lowerBoundLift_translationNumber_le_lowerRotNum x,
    by
      rw [lowerRotNum_def, upperRotNum_def]
      exact Filter.liminf_le_limsup (F.isBoundedUnder_le_iterate_sub_div x)
        (F.isBoundedUnder_ge_iterate_sub_div x),
    F.upperRotNum_le_upperBoundLift_translationNumber x⟩

/-- **Rotation interval theorem (pointwise rotation set)**:
$\mathrm{Rot}(F) = [\tau(F_\ell), \tau(F_u)]$ for every $F \in \mathcal{L}_1$. -/
theorem rotSet_eq_Icc (F : CircleDeg1Map) :
    rotSet F = Icc F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber := by
  refine subset_antisymm ?_ F.Icc_subset_rotSet
  intro ρ hρ
  obtain ⟨x, hx, rfl⟩ := (mem_rotSet_iff F ρ).mp hρ
  have hb := rotNums_between F x
  rw [lowerRotNum_def, upperRotNum_def] at hb
  exact ⟨hb.1.trans_eq hx.tendsto_rotNum.liminf_eq,
    hx.tendsto_rotNum.limsup_eq.symm.trans_le hb.2.2⟩

/-- **Rotation interval theorem (upper rotation set)**:
$\overline{\mathrm{Rot}}(F) = [\tau(F_\ell), \tau(F_u)]$ for every $F \in \mathcal{L}_1$. -/
theorem upperRotSet_eq_Icc (F : CircleDeg1Map) :
    upperRotSet F = Icc F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber := by
  refine subset_antisymm ?_ (F.rotSet_eq_Icc ▸ fun ρ hρ ↦ ?_)
  · intro ρ hρ
    obtain ⟨x, rfl⟩ := (mem_upperRotSet_iff F ρ).mp hρ
    have hb := rotNums_between F x
    exact ⟨hb.1.trans hb.2.1, hb.2.2⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_rotSet_iff F ρ).mp hρ
    exact (mem_upperRotSet_iff F _).mpr
      ⟨x, by rw [upperRotNum_def]; exact hx.tendsto_rotNum.limsup_eq⟩

/-- **Rotation interval theorem (lower rotation set)**:
$\underline{\mathrm{Rot}}(F) = [\tau(F_\ell), \tau(F_u)]$ for every $F \in \mathcal{L}_1$. -/
theorem lowerRotSet_eq_Icc (F : CircleDeg1Map) :
    lowerRotSet F = Icc F.lowerBoundLift.translationNumber F.upperBoundLift.translationNumber := by
  refine subset_antisymm ?_ (F.rotSet_eq_Icc ▸ fun ρ hρ ↦ ?_)
  · intro ρ hρ
    obtain ⟨x, rfl⟩ := (mem_lowerRotSet_iff F ρ).mp hρ
    have hb := rotNums_between F x
    exact ⟨hb.1, hb.2.1.trans hb.2.2⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_rotSet_iff F ρ).mp hρ
    exact (mem_lowerRotSet_iff F _).mpr
      ⟨x, by rw [lowerRotNum_def]; exact hx.tendsto_rotNum.liminf_eq⟩

/-- Ordering of rotation interval endpoints: $\tau(F_\ell) \le \tau(F_u)$ for every
$F \in \mathcal{L}_1$. -/
theorem lowerBoundLift_translationNumber_le_upperBoundLift_translationNumber (F : CircleDeg1Map) :
    F.lowerBoundLift.translationNumber ≤ F.upperBoundLift.translationNumber :=
  _root_.CircleDeg1Lift.translationNumber_mono fun x ↦ by
    simpa only [coe_lowerBoundLift, coe_upperBoundLift] using
      (F.lowerBoundMap_le_coe x).trans (F.coe_le_upperBoundMap x)

/-- Nonemptiness of `rotSet F` for every $F \in \mathcal{L}_1$. -/
theorem rotSet_nonempty (F : CircleDeg1Map) : (rotSet F).Nonempty := by
  rw [F.rotSet_eq_Icc]
  exact nonempty_Icc.mpr F.lowerBoundLift_translationNumber_le_upperBoundLift_translationNumber

end CircleDeg1Map

end RotationIntervalTheorem

section EndpointContinuity

/-- Continuity of the lower rotation interval endpoint $F \mapsto \tau(F_\ell)$ on $\mathcal{L}_1$.
-/
theorem continuous_lowerBoundLift_translationNumber :
    Continuous fun F : CircleDeg1Map ↦ F.lowerBoundLift.translationNumber := by
  have heq : (fun F : CircleDeg1Map ↦ F.lowerBoundLift.translationNumber) =
      (fun G : CircleDeg1Map ↦ rotNum G 0) ∘ CircleDeg1Map.lowerBoundMap :=
    funext fun F ↦ by simpa [CircleDeg1Map.coe_lowerBoundLift] using
      (CircleDeg1Lift.rotNum_eq_translationNumber F.lowerBoundLift 0).symm
  rw [heq]
  exact continuousOn_rotNum_monotone.comp_continuous
    (LipschitzWith.of_dist_le_mul (K := 1) fun F G ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        CircleDeg1Map.dist_lowerBoundMap_le F G).continuous
    CircleDeg1Map.monotone_lowerBoundMap

/-- Continuity of the upper rotation interval endpoint $F \mapsto \tau(F_u)$ on $\mathcal{L}_1$.
-/
theorem continuous_upperBoundLift_translationNumber :
    Continuous fun F : CircleDeg1Map ↦ F.upperBoundLift.translationNumber := by
  have heq : (fun F : CircleDeg1Map ↦ F.upperBoundLift.translationNumber) =
      (fun G : CircleDeg1Map ↦ rotNum G 0) ∘ CircleDeg1Map.upperBoundMap :=
    funext fun F ↦ by simpa [CircleDeg1Map.coe_upperBoundLift] using
      (CircleDeg1Lift.rotNum_eq_translationNumber F.upperBoundLift 0).symm
  rw [heq]
  exact continuousOn_rotNum_monotone.comp_continuous
    (LipschitzWith.of_dist_le_mul (K := 1) fun F G ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        CircleDeg1Map.dist_upperBoundMap_le F G).continuous
    CircleDeg1Map.monotone_upperBoundMap

/-- Joint continuity of the rotation interval endpoints $F \mapsto (\tau(F_\ell), \tau(F_u))$ on
$\mathcal{L}_1$. -/
theorem continuous_rotSet_endpoints :
    Continuous fun F : CircleDeg1Map ↦
      (F.lowerBoundLift.translationNumber, F.upperBoundLift.translationNumber) :=
  continuous_lowerBoundLift_translationNumber.prodMk continuous_upperBoundLift_translationNumber

end EndpointContinuity

section BoundWitnesses

namespace CircleDeg1Map

private lemma sin_two_pi_quarter : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

private lemma sin_two_pi_three_quarters : Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = -1 := by
  rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]

/-- Non-monotone witness with nondegenerate rotation interval: `sineLift 1` satisfies
`rotSet (sineLift 1) = Set.Icc (-1) 1`. -/
theorem rotSet_sineLift_one : rotSet (sineLift 1) = Set.Icc (-1) 1 := by
  have hl0 : lowerBoundMap (sineLift 1) (3 / 4) = 3 / 4 + (-1 : ℤ) := by
    refine le_antisymm ((lowerBoundMap_le (sineLift 1) le_rfl).trans_eq (by
      rw [sineLift_apply, sin_two_pi_three_quarters]; norm_num))
      ((le_lowerBoundMap_iff (sineLift 1)).mpr fun y _ ↦ ?_)
    rw [sineLift_apply, one_mul]; linarith [Real.neg_one_le_sin (2 * Real.pi * y)]
  have hu0 : upperBoundMap (sineLift 1) (1 / 4) = 1 / 4 + (1 : ℤ) := by
    refine le_antisymm ((upperBoundMap_le_iff (sineLift 1)).mpr fun y _ ↦ ?_)
      ((by rw [sineLift_apply, sin_two_pi_quarter]; norm_num :
        1 / 4 + ((1 : ℤ) : ℝ) ≤ sineLift 1 (1 / 4)).trans (le_upperBoundMap (sineLift 1) le_rfl))
    rw [sineLift_apply, one_mul]; linarith [Real.sin_le_one (2 * Real.pi * y)]
  have hl : (sineLift 1).lowerBoundLift.translationNumber = -1 := by
    simpa using (sineLift 1).lowerBoundLift.translationNumber_of_eq_add_int
      (x := 3 / 4) (m := -1) (by simpa using hl0)
  have hu : (sineLift 1).upperBoundLift.translationNumber = 1 := by
    simpa using (sineLift 1).upperBoundLift.translationNumber_of_eq_add_int
      (x := 1 / 4) (m := 1) (by simpa using hu0)
  rw [(sineLift 1).rotSet_eq_Icc, hl, hu]

/-- Non-monotone witness with singleton rotation set: `sineLift (1 / 2)` is not monotone yet
has `rotSet (sineLift (1 / 2)) = {0}`. -/
theorem not_monotone_sineLift_half : ¬ Monotone (sineLift (1 / 2)) := fun hmono ↦ by
  have h14 : sineLift (1 / 2) (1 / 4) = 3 / 4 := by
    rw [sineLift_apply, sin_two_pi_quarter]; norm_num
  have h34 : sineLift (1 / 2) (3 / 4) = 1 / 4 := by
    rw [sineLift_apply, sin_two_pi_three_quarters]; norm_num
  linarith [hmono (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]

/-- Rotation set of the non-monotone lift `sineLift (1 / 2)` is the singleton `{0}`. -/
theorem rotSet_sineLift_half : rotSet (sineLift (1 / 2)) = {0} := by
  have h0 : sineLift (1 / 2) 0 = 0 := by simp
  have hl0 : lowerBoundMap (sineLift (1 / 2)) 0 = 0 + (0 : ℤ) := by
    refine le_antisymm (by simpa [h0] using lowerBoundMap_le (sineLift (1 / 2)) (x := 0) le_rfl)
      ((le_lowerBoundMap_iff (sineLift (1 / 2))).mpr fun y hy ↦ ?_)
    rw [Int.cast_zero, add_zero, sineLift_apply]
    rcases le_or_gt y (1 / 2) with hy12 | hy12
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.two_pi_pos.le hy)
        (by nlinarith [Real.pi_pos])]
    · linarith [Real.neg_one_le_sin (2 * Real.pi * y)]
  have hu0 : upperBoundMap (sineLift (1 / 2)) 0 = 0 + (0 : ℤ) := by
    refine le_antisymm ((upperBoundMap_le_iff (sineLift (1 / 2))).mpr fun y hy ↦ ?_)
      (by simpa [h0] using le_upperBoundMap (sineLift (1 / 2)) (x := 0) le_rfl)
    rw [Int.cast_zero, add_zero, sineLift_apply]
    rcases le_or_gt (-1 / 2) y with hy12 | hy12
    · have hpos := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos] : 0 ≤ -(2 * Real.pi * y))
        (by nlinarith [Real.pi_pos] : -(2 * Real.pi * y) ≤ Real.pi)
      rw [Real.sin_neg] at hpos; linarith
    · linarith [Real.sin_le_one (2 * Real.pi * y)]
  have hl : (sineLift (1 / 2)).lowerBoundLift.translationNumber = 0 := by
    simpa using (sineLift (1 / 2)).lowerBoundLift.translationNumber_of_eq_add_int
      (x := 0) (m := 0) (by simpa using hl0)
  have hu : (sineLift (1 / 2)).upperBoundLift.translationNumber = 0 := by
    simpa using (sineLift (1 / 2)).upperBoundLift.translationNumber_of_eq_add_int
      (x := 0) (m := 0) (by simpa using hu0)
  rw [(sineLift (1 / 2)).rotSet_eq_Icc, hl, hu, Icc_self]

/-- Monotonicity of `flatCollapseLift` on $\mathbb{R}$. -/
theorem monotone_flatCollapseLift : Monotone flatCollapseLift := fun x y hxy ↦ by
  rw [flatCollapseLift_apply, flatCollapseLift_apply]
  have hnorm : ‖(y : UnitAddCircle)‖ - ‖(x : UnitAddCircle)‖ ≤ y - x :=
    calc ‖(y : UnitAddCircle)‖ - ‖(x : UnitAddCircle)‖
        ≤ ‖(y : UnitAddCircle) - (x : UnitAddCircle)‖ := norm_sub_norm_le _ _
      _ = ‖((y - x : ℝ) : UnitAddCircle)‖ := by rw [AddCircle.coe_sub]
      _ ≤ |y - x| := by simpa using UnitAddCircle.norm_coe_le_abs_add_int (y - x) 0
      _ = y - x := abs_of_nonneg (sub_nonneg.mpr hxy)
  linarith

/-- Concrete lifted-cycle witness for `flatCollapseLift`: `(1, 0)` at `0` avoids
`constancyLocus flatCollapseLift` even though `(0, 1 / 2) ⊆ constancyLocus flatCollapseLift`. -/
theorem exists_isLiftedCycle_flatCollapseLift :
    IsLiftedCycle flatCollapseLift 0 1 0 ∧
      ∀ j : ℕ, ∀ m : ℤ, flatCollapseLift^[j] 0 + m ∉ constancyLocus flatCollapseLift := by
  have h0 : flatCollapseLift 0 = 0 := by simp [flatCollapseLift_apply]
  have hfix : ∀ j : ℕ, flatCollapseLift^[j] 0 = 0 := fun j ↦ by
    induction j with | zero => rfl | succ k ih => rw [iterate_succ_apply', ih, h0]
  have h0_ncon : (0 : ℝ) ∉ constancyLocus flatCollapseLift := by
    intro hcon
    obtain ⟨a, b, h0ab, hc⟩ := (mem_constancyLocus_iff flatCollapseLift 0).mp hcon
    let y : ℝ := max a (-1 / 2) / 2
    have hmax_neg : max a (-1 / 2) < 0 := max_lt h0ab.1 (by norm_num)
    have hy_neg : y < 0 := by dsimp [y]; linarith
    have hy_mem : y ∈ Ioo a b :=
      ⟨by dsimp [y]; linarith [le_max_left a (-1 / 2), hmax_neg], hy_neg.trans h0ab.2⟩
    have hy_abs : |y| ≤ |1| / 2 := abs_le.mpr
      ⟨by rw [abs_one]; dsimp [y]; linarith [le_max_right a (-1 / 2)], by rw [abs_one]; linarith⟩
    have hnorm : ‖(y : UnitAddCircle)‖ = -y := by
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hy_abs, abs_of_neg hy_neg]
    have heq := hc y hy_mem 0 h0ab; rw [flatCollapseLift_apply, hnorm, h0] at heq; linarith
  refine ⟨(isLiftedCycle_iff flatCollapseLift 0 1 0).mpr
      ⟨zero_lt_one, by simp [flatCollapseLift_apply], fun _ _ _ _ _ ↦ by omega⟩,
    fun j m ↦ ?_⟩
  rw [hfix j, mem_constancyLocus_add_int_iff flatCollapseLift.map_add_one]; exact h0_ncon

end CircleDeg1Map

end BoundWitnesses

end PaperLib.Dynamics
