module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovRectangle
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift

/-!
# Smale Spaces, Resolving Semiconjugacies, and the Topological Anosov Bridge

This module defines Ruelle–Putnam Smale spaces (`Dynamics.IsSmaleSpace`) and `s`- and `u`-resolving
semiconjugacies (`Dynamics.IsSResolving`, `Dynamics.IsUResolving`), proves inversion symmetry,
establishes the bridge from compact Smale spaces to two-sided expansivity, canonical coordinates,
two-sided shadowing, topological Anosov structure, and Smale bracket scales, and provides
nontrivial positive and negative witnesses via bilateral shifts, topological Markov shifts, and
connected identity homeomorphisms.

## Main declarations

- `Dynamics.IsSmaleSpace`, `Dynamics.isSmaleSpace_def`, `Dynamics.isSmaleSpace_iff`,
  `Dynamics.IsSmaleSpace.symm`, `Dynamics.isSmaleSpace_symm_iff`: Ruelle–Putnam Smale space
  predicate and inversion symmetry.
- `Dynamics.IsSResolving`, `Dynamics.isSResolving_def`, `Dynamics.isSResolving_iff`,
  `Dynamics.IsUResolving`, `Dynamics.isUResolving_def`, `Dynamics.isUResolving_iff`,
  `Dynamics.isSResolving_symm_iff_isUResolving`, `Dynamics.isUResolving_symm_iff_isSResolving`:
  `s`-resolving and `u`-resolving semiconjugacies and duality under inversion.
- `Dynamics.IsSmaleSpace.isTwoSidedExpansive`, `Dynamics.IsSmaleSpace.hasCanonicalCoordinates`,
  `Dynamics.IsSmaleSpace.hasTwoSidedShadowing`, `Dynamics.IsSmaleSpace.isTopologicalAnosov`,
  `Dynamics.IsSmaleSpace.exists_isSmaleBracketScale`: compact Smale-space bridge to topological
  Anosov dynamics and Smale bracket scale pairs.
- `Dynamics.isSmaleSpace_twoSidedShift`, `Dynamics.isSmaleSpace_twoSidedShift_fin_two`,
  `Dynamics.isSmaleSpace_twoSidedMarkovShift`, `Dynamics.not_isSmaleSpace_refl`,
  `Dynamics.not_isSmaleSpace_refl_Icc`, `Dynamics.exists_nontrivial_isSmaleSpace`,
  `Dynamics.exists_nontrivial_not_isSmaleSpace`, `Dynamics.exists_nontrivial_isSResolving`,
  `Dynamics.exists_nontrivial_not_isSResolving`, `Dynamics.exists_nontrivial_isUResolving`,
  `Dynamics.exists_nontrivial_not_isUResolving`: positive and negative nontrivial witnesses.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Smale spaces and inversion symmetry -/

section SmaleSpaceDef

variable {X : Type*} [MetricSpace X]

/-- A homeomorphism `f : X ≃ₜ X` on a metric space `X` defines a Smale space (Ruelle–Putnam
axioms) if there exist a bracket scale `ε > 0`, a contraction constant `lam ∈ (0, 1)`, and a local
bracket `br : X → X → X` continuous on `{(x, y) | dist x y < ε}` satisfying idempotence
`br x x = x`, the rectangular-band laws `br x (br y z) = br x z` and `br (br x y) z = br x z`,
equivariance `br (f x) (f y) = f (br x y)`, uniform forward contraction along local stable sets,
and uniform backward contraction along local unstable sets. -/
def IsSmaleSpace (f : X ≃ₜ X) : Prop :=
  ∃ (ε lam : ℝ) (br : X → X → X),
    0 < ε ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      ContinuousOn (fun p : X × X ↦ br p.1 p.2) {p : X × X | dist p.1 p.2 < ε} ∧
      (∀ x, br x x = x) ∧
      (∀ x y z, dist x y < ε → dist y z < ε → dist x z < ε →
        dist x (br y z) < ε → dist (br x y) z < ε →
        br x (br y z) = br x z ∧ br (br x y) z = br x z) ∧
      (∀ x y, dist x y < ε → dist (f x) (f y) < ε → br (f x) (f y) = f (br x y)) ∧
      (∀ x y z, dist y x < ε → dist z x < ε → br y x = x → br z x = x →
        ∀ n : ℕ, 0 < n → dist ((⇑f)^[n] y) ((⇑f)^[n] z) ≤ lam ^ n * dist y z) ∧
      (∀ x y z, dist x y < ε → dist x z < ε → br x y = x → br x z = x →
        ∀ n : ℕ, 0 < n → dist ((⇑f.symm)^[n] y) ((⇑f.symm)^[n] z) ≤ lam ^ n * dist y z)

lemma isSmaleSpace_def (f : X ≃ₜ X) :
    IsSmaleSpace f =
      (∃ (ε lam : ℝ) (br : X → X → X),
        0 < ε ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧
          ContinuousOn (fun p : X × X ↦ br p.1 p.2) {p : X × X | dist p.1 p.2 < ε} ∧
          (∀ x, br x x = x) ∧
          (∀ x y z, dist x y < ε → dist y z < ε → dist x z < ε →
            dist x (br y z) < ε → dist (br x y) z < ε →
            br x (br y z) = br x z ∧ br (br x y) z = br x z) ∧
          (∀ x y, dist x y < ε → dist (f x) (f y) < ε → br (f x) (f y) = f (br x y)) ∧
          (∀ x y z, dist y x < ε → dist z x < ε → br y x = x → br z x = x →
            ∀ n : ℕ, 0 < n → dist ((⇑f)^[n] y) ((⇑f)^[n] z) ≤ lam ^ n * dist y z) ∧
          (∀ x y z, dist x y < ε → dist x z < ε → br x y = x → br x z = x →
            ∀ n : ℕ, 0 < n → dist ((⇑f.symm)^[n] y) ((⇑f.symm)^[n] z) ≤ lam ^ n * dist y z)) :=
  rfl

@[simp, grind =] lemma isSmaleSpace_iff {f : X ≃ₜ X} :
    IsSmaleSpace f ↔
      ∃ (ε lam : ℝ) (br : X → X → X),
        0 < ε ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧
          ContinuousOn (fun p : X × X ↦ br p.1 p.2) {p : X × X | dist p.1 p.2 < ε} ∧
          (∀ x, br x x = x) ∧
          (∀ x y z, dist x y < ε → dist y z < ε → dist x z < ε →
            dist x (br y z) < ε → dist (br x y) z < ε →
            br x (br y z) = br x z ∧ br (br x y) z = br x z) ∧
          (∀ x y, dist x y < ε → dist (f x) (f y) < ε → br (f x) (f y) = f (br x y)) ∧
          (∀ x y z, dist y x < ε → dist z x < ε → br y x = x → br z x = x →
            ∀ n : ℕ, 0 < n → dist ((⇑f)^[n] y) ((⇑f)^[n] z) ≤ lam ^ n * dist y z) ∧
          (∀ x y z, dist x y < ε → dist x z < ε → br x y = x → br x z = x →
            ∀ n : ℕ, 0 < n → dist ((⇑f.symm)^[n] y) ((⇑f.symm)^[n] z) ≤ lam ^ n * dist y z) :=
  Iff.rfl

/-- Inversion symmetry: if `f` is a Smale space, then `f⁻¹` is a Smale space with transposed
bracket `(x, y) ↦ br y x`. -/
theorem IsSmaleSpace.symm {f : X ≃ₜ X} (hf : IsSmaleSpace f) : IsSmaleSpace f.symm := by
  obtain ⟨ε, lam, br, hε, hlam, hcont, hidem, hassoc, hequiv, huc, hue⟩ := hf
  refine ⟨ε, lam, fun x y ↦ br y x, hε, hlam, ?_, hidem, ?_, ?_, ?_, ?_⟩
  · have hswap : MapsTo Prod.swap {p : X × X | dist p.1 p.2 < ε} {p : X × X | dist p.1 p.2 < ε} :=
      fun p hp ↦ by simpa only [Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, dist_comm] using hp
    exact hcont.comp continuous_swap.continuousOn hswap
  · intro x y z hxy hyz hxz hxbr hbrz
    have h := hassoc z y x (dist_comm y z ▸ hyz) (dist_comm x y ▸ hxy) (dist_comm x z ▸ hxz)
      (dist_comm _ z ▸ hbrz) (dist_comm x _ ▸ hxbr)
    exact ⟨h.2, h.1⟩
  · intro x y hxy hsymm
    apply f.injective
    rw [f.apply_symm_apply]
    have heq := hequiv (f.symm y) (f.symm x) (dist_comm (f.symm x) (f.symm y) ▸ hsymm)
      (by simpa only [f.apply_symm_apply, dist_comm] using hxy)
    simpa only [f.apply_symm_apply] using heq.symm
  · intro x y z hyx hzx hby hbz n hn
    exact hue x y z (dist_comm y x ▸ hyx) (dist_comm z x ▸ hzx) hby hbz n hn
  · intro x y z hxy hxz hby hbz n hn
    simpa only [Homeomorph.symm_symm] using
      huc x y z (dist_comm x y ▸ hxy) (dist_comm x z ▸ hxz) hby hbz n hn

/-- Inversion equivalence for `Dynamics.IsSmaleSpace`. -/
theorem isSmaleSpace_symm_iff {f : X ≃ₜ X} : IsSmaleSpace f.symm ↔ IsSmaleSpace f :=
  ⟨fun h ↦ h.symm, IsSmaleSpace.symm⟩

end SmaleSpaceDef

/-! ### 2. `s`-resolving and `u`-resolving semiconjugacies -/

section ResolvingMaps

variable {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]

/-- A map `π : X → Y` is `s`-resolving between `f : X ≃ₜ X` and `g : Y ≃ₜ Y` if `π` is a
semiconjugacy (`π ∘ f = g ∘ π`) whose restriction to every global stable set `stableSet f x` is
injective. -/
def IsSResolving (f : X ≃ₜ X) (g : Y ≃ₜ Y) (π : X → Y) : Prop :=
  Function.Semiconj π f g ∧ ∀ x : X, Set.InjOn π (stableSet f x)

lemma isSResolving_def (f : X ≃ₜ X) (g : Y ≃ₜ Y) (π : X → Y) :
    IsSResolving f g π = (Function.Semiconj π f g ∧ ∀ x : X, Set.InjOn π (stableSet f x)) := rfl

@[simp, grind =] lemma isSResolving_iff {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} :
    IsSResolving f g π ↔ Function.Semiconj π f g ∧ ∀ x : X, Set.InjOn π (stableSet f x) := Iff.rfl

/-- A map `π : X → Y` is `u`-resolving between `f : X ≃ₜ X` and `g : Y ≃ₜ Y` if `π` is a
semiconjugacy (`π ∘ f = g ∘ π`) whose restriction to every global unstable set `unstableSet f x` is
injective. -/
def IsUResolving (f : X ≃ₜ X) (g : Y ≃ₜ Y) (π : X → Y) : Prop :=
  Function.Semiconj π f g ∧ ∀ x : X, Set.InjOn π (unstableSet f x)

lemma isUResolving_def (f : X ≃ₜ X) (g : Y ≃ₜ Y) (π : X → Y) :
    IsUResolving f g π = (Function.Semiconj π f g ∧ ∀ x : X, Set.InjOn π (unstableSet f x)) := rfl

@[simp, grind =] lemma isUResolving_iff {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} :
    IsUResolving f g π ↔ Function.Semiconj π f g ∧ ∀ x : X, Set.InjOn π (unstableSet f x) := Iff.rfl

private lemma semiconj_homeomorph_symm_iff {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} :
    Function.Semiconj π f.symm g.symm ↔ Function.Semiconj π f g :=
  ⟨fun h x ↦ by
    have hx := congrArg g (h (f x))
    simpa only [f.symm_apply_apply, g.apply_symm_apply] using hx.symm,
    fun h x ↦ h.inverses_right f.right_inv g.left_inv x⟩

/-- Duality under inversion: `π` is `s`-resolving for `(f⁻¹, g⁻¹)` iff `π` is `u`-resolving for
`(f, g)`. -/
theorem isSResolving_symm_iff_isUResolving {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} :
    IsSResolving f.symm g.symm π ↔ IsUResolving f g π := by
  simp only [isSResolving_iff, isUResolving_iff, semiconj_homeomorph_symm_iff,
    ← unstableSet_eq_stableSet_symm]

/-- Duality under inversion: `π` is `u`-resolving for `(f⁻¹, g⁻¹)` iff `π` is `s`-resolving for
`(f, g)`. -/
theorem isUResolving_symm_iff_isSResolving {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} :
    IsUResolving f.symm g.symm π ↔ IsSResolving f g π := by
  rw [← isSResolving_symm_iff_isUResolving, Homeomorph.symm_symm, Homeomorph.symm_symm]

/-- Every injective semiconjugacy is `s`-resolving. -/
theorem IsSResolving.of_injective {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y}
    (hsemi : Function.Semiconj π f g) (hinj : Function.Injective π) : IsSResolving f g π :=
  ⟨hsemi, fun _ ↦ hinj.injOn⟩

/-- Every injective semiconjugacy is `u`-resolving. -/
theorem IsUResolving.of_injective {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y}
    (hsemi : Function.Semiconj π f g) (hinj : Function.Injective π) : IsUResolving f g π :=
  ⟨hsemi, fun _ ↦ hinj.injOn⟩

/-- The identity map on `X` is `s`-resolving for any `f : X ≃ₜ X`. -/
theorem isSResolving_id (f : X ≃ₜ X) : IsSResolving f f id :=
  IsSResolving.of_injective (fun _ ↦ rfl) Function.injective_id

/-- The identity map on `X` is `u`-resolving for any `f : X ≃ₜ X`. -/
theorem isUResolving_id (f : X ≃ₜ X) : IsUResolving f f id :=
  IsUResolving.of_injective (fun _ ↦ rfl) Function.injective_id

end ResolvingMaps

/-! ### 3. Compact Smale-space bridge to expansivity, canonical coordinates, and shadowing -/

section SmaleSpaceBridge

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma exists_bracket_dist_lt_of_compact {ε : ℝ} {br : X → X → X} (hε : 0 < ε)
    (hcont : ContinuousOn (fun p : X × X ↦ br p.1 p.2) {p : X × X | dist p.1 p.2 < ε})
    (hidem : ∀ x, br x x = x) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, δ ≤ min ε r ∧
      ∀ x y : X, dist x y < δ → dist x (br x y) < r ∧ dist (br x y) y < r := by
  by_contra! hall
  have hseq : ∀ n : ℕ, ∃ p : X × X,
      dist p.1 p.2 < min (min ε r) (1 / ((n : ℝ) + 1)) ∧
        (r ≤ dist p.1 (br p.1 p.2) ∨ r ≤ dist (br p.1 p.2) p.2) := fun n ↦ by
    have hδpos : 0 < min (min ε r) (1 / ((n : ℝ) + 1)) := lt_min (lt_min hε hr) (by positivity)
    obtain ⟨x, y, hxy, hnot⟩ := hall (min (min ε r) (1 / ((n : ℝ) + 1))) hδpos (min_le_left _ _)
    refine ⟨(x, y), hxy, ?_⟩
    by_contra! hlt
    linarith [hnot hlt.1, hlt.2]
  choose p hp using hseq
  obtain ⟨q, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := p) (fun _ ↦ mem_univ _)
  have hdist0 : dist q.1 q.2 = 0 := by
    have htd : Tendsto (fun k ↦ dist (p (φ k)).1 (p (φ k)).2) atTop (nhds (dist q.1 q.2)) :=
      (continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hφ_tend
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hle : dist q.1 q.2 ≤ 0 := le_of_tendsto_of_tendsto htd h0 (Eventually.of_forall fun k ↦
      ((hp (φ k)).1.trans_le (min_le_right _ _)).le)
    exact le_antisymm hle dist_nonneg
  have hqeq : q.1 = q.2 := dist_eq_zero.mp hdist0
  have hqmem : q ∈ {p : X × X | dist p.1 p.2 < ε} := by
    simpa only [Set.mem_ofPred_eq, hqeq, dist_self] using hε
  have hopen : IsOpen {p : X × X | dist p.1 p.2 < ε} :=
    isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hbr_tend : Tendsto (fun k ↦ br (p (φ k)).1 (p (φ k)).2) atTop (nhds q.1) := by
    have hca : ContinuousAt (fun z : X × X ↦ br z.1 z.2) q :=
      hcont.continuousAt (hopen.mem_nhds hqmem)
    have ht := hca.tendsto.comp hφ_tend
    rwa [hqeq, hidem q.2, ← hqeq] at ht
  have hfst : Tendsto (fun k ↦ (p (φ k)).1) atTop (nhds q.1) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hsnd : Tendsto (fun k ↦ (p (φ k)).2) atTop (nhds q.1) := by
    rw [hqeq]; exact continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hd1 : Tendsto (fun k ↦ dist (p (φ k)).1 (br (p (φ k)).1 (p (φ k)).2)) atTop (nhds 0) := by
    simpa only [dist_self] using hfst.dist hbr_tend
  have hd2 : Tendsto (fun k ↦ dist (br (p (φ k)).1 (p (φ k)).2) (p (φ k)).2) atTop (nhds 0) := by
    simpa only [dist_self] using hbr_tend.dist hsnd
  have hev := (hd1.eventually (gt_mem_nhds hr)).and (hd2.eventually (gt_mem_nhds hr))
  obtain ⟨k, hk1, hk2⟩ := hev.exists
  rcases (hp (φ k)).2 with h1 | h2 <;> linarith

/-- Every compact Smale space is two-sided expansive. -/
theorem IsSmaleSpace.isTwoSidedExpansive {f : X ≃ₜ X} (hf : IsSmaleSpace f) :
    IsTwoSidedExpansive f := by
  obtain ⟨ε, lam, br, hε, hlam, hcont, hidem, hassoc, hequiv, huc, hue⟩ := hf
  obtain ⟨δ, hδ_pos, hδ_le, hbr_close⟩ :=
    exists_bracket_dist_lt_of_compact hε hcont hidem (half_pos hε)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (hδ_le.trans (min_le_right _ _)) (half_lt_self hε)
  refine ⟨δ / 2, half_pos hδ_pos, fun x y hxy ↦ ?_⟩
  let xn : ℤ → X := fun n ↦ (f ^ n) x
  let yn : ℤ → X := fun n ↦ (f ^ n) y
  let wn : ℤ → X := fun n ↦ br (xn n) (yn n)
  have hdist_xy : ∀ n : ℤ, dist (xn n) (yn n) < δ :=
    fun n ↦ (hxy n).trans_lt (half_lt_self hδ_pos)
  have hdist_xw : ∀ n : ℤ, dist (xn n) (wn n) < ε / 2 :=
    fun n ↦ (hbr_close (xn n) (yn n) (hdist_xy n)).1
  have hdist_wy : ∀ n : ℤ, dist (wn n) (yn n) < ε / 2 :=
    fun n ↦ (hbr_close (xn n) (yn n) (hdist_xy n)).2
  have hdist_yx : ∀ n : ℤ, dist (yn n) (xn n) < δ :=
    fun n ↦ dist_comm (xn n) (yn n) ▸ hdist_xy n
  have hbr_wx : ∀ n : ℤ, br (wn n) (xn n) = xn n := fun n ↦ by
    have h1 := (hbr_close (yn n) (xn n) (hdist_yx n)).2
    have h := hassoc (xn n) (yn n) (xn n) ((hdist_xy n).trans hδ_lt_ε)
      ((hdist_yx n).trans hδ_lt_ε) (by simpa only [dist_self] using hε)
      (by rw [dist_comm]; exact h1.trans (half_lt_self hε))
      (by rw [dist_comm]; exact (hdist_xw n).trans (half_lt_self hε))
    exact h.2.trans (hidem (xn n))
  have hbr_yw : ∀ n : ℤ, br (yn n) (wn n) = yn n := fun n ↦ by
    have h1 := (hbr_close (yn n) (xn n) (hdist_yx n)).1
    have h := hassoc (yn n) (xn n) (yn n) ((hdist_yx n).trans hδ_lt_ε)
      ((hdist_xy n).trans hδ_lt_ε) (by simpa only [dist_self] using hε)
      ((dist_comm (wn n) (yn n) ▸ hdist_wy n).trans (half_lt_self hε))
      ((dist_comm (yn n) _ ▸ h1).trans (half_lt_self hε))
    exact h.1.trans (hidem (yn n))
  have hstep : ∀ n : ℤ, wn (n + 1) = f (wn n) := fun n ↦ by
    have hfx : f (xn n) = xn (n + 1) := by
      dsimp only [xn]; rw [add_comm n 1, homeomorph_zpow_add_apply, zpow_one]
    have hfy : f (yn n) = yn (n + 1) := by
      dsimp only [yn]; rw [add_comm n 1, homeomorph_zpow_add_apply, zpow_one]
    dsimp only [wn]
    rw [← hfx, ← hfy]
    exact hequiv (xn n) (yn n) ((hdist_xy n).trans hδ_lt_ε)
      (by rw [hfx, hfy]; exact (hdist_xy (n + 1)).trans hδ_lt_ε)
  have hwn_zpow : ∀ n : ℤ, wn n = (f ^ n) (wn 0) := by
    have hnat : ∀ m : ℕ, wn (m : ℤ) = (f ^ (m : ℤ)) (wn 0) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, hstep (m : ℤ), ih, add_comm (m : ℤ) 1,
          homeomorph_zpow_add_apply, zpow_one]
    have hneg : ∀ m : ℕ, wn (-(m : ℤ)) = (f ^ (-(m : ℤ))) (wn 0) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        apply f.injective
        have hl := (hstep (-((m + 1 : ℕ) : ℤ))).symm
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega] at hl
        rw [hl, ih]
        change (f ^ (-(m : ℤ))) (wn 0) = (f ^ (1 : ℤ)) ((f ^ (-((m + 1 : ℕ) : ℤ))) (wn 0))
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun k : ℤ ↦ (f ^ k) (wn 0)) (by omega)
    intro n
    cases n with
    | ofNat m => exact hnat m
    | negSucc m => exact hneg (m + 1)
  have hwx : wn 0 = x := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have hbound : ∀ m : ℕ, 0 < m → dist (wn 0) x ≤ lam ^ m * (ε / 2) := fun m hm ↦ by
      have hfm_w : (⇑f)^[m] (wn (-(m : ℤ))) = wn 0 := by
        rw [hwn_zpow, ← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply,
          add_neg_cancel, zpow_zero, Homeomorph.one_apply]
      have hfm_x : (⇑f)^[m] (xn (-(m : ℤ))) = x := by
        dsimp only [xn]
        rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply, add_neg_cancel,
          zpow_zero, Homeomorph.one_apply]
      have hc := huc (xn (-(m : ℤ))) (wn (-(m : ℤ))) (xn (-(m : ℤ)))
        ((dist_comm (xn _) (wn _) ▸ hdist_xw (-(m : ℤ))).trans (half_lt_self hε))
        (by simpa only [dist_self] using hε) (hbr_wx (-(m : ℤ))) (hidem _) m hm
      rw [hfm_w, hfm_x] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left
        (dist_comm (xn _) (wn _) ▸ (hdist_xw (-(m : ℤ))).le) (pow_nonneg hlam.1.le m))
    have htend : Tendsto (fun m : ℕ ↦ lam ^ m * (ε / 2)) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const (ε / 2)
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun m hm ↦ hbound m (by omega)⟩)
  have hwy : wn 0 = y := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have hbound : ∀ m : ℕ, 0 < m → dist (wn 0) y ≤ lam ^ m * (ε / 2) := fun m hm ↦ by
      have hfm_w : (⇑f.symm)^[m] (wn (m : ℤ)) = wn 0 := by
        rw [hwn_zpow, ← homeomorph_zpow_natCast_eq_iterate, homeomorph_symm_zpow_apply,
          ← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
      have hfm_y : (⇑f.symm)^[m] (yn (m : ℤ)) = y := by
        dsimp only [yn]
        rw [← homeomorph_zpow_natCast_eq_iterate, homeomorph_symm_zpow_apply,
          ← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
      have he := hue (yn (m : ℤ)) (wn (m : ℤ)) (yn (m : ℤ))
        ((dist_comm (wn _) (yn _) ▸ hdist_wy (m : ℤ)).trans (half_lt_self hε))
        (by simpa only [dist_self] using hε) (hbr_yw (m : ℤ)) (hidem _) m hm
      rw [hfm_w, hfm_y] at he
      exact he.trans (mul_le_mul_of_nonneg_left (hdist_wy (m : ℤ)).le (pow_nonneg hlam.1.le m))
    have htend : Tendsto (fun m : ℕ ↦ lam ^ m * (ε / 2)) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const (ε / 2)
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun m hm ↦ hbound m (by omega)⟩)
  exact hwx.symm.trans hwy

/-- Every compact Smale space has canonical coordinates. -/
theorem IsSmaleSpace.hasCanonicalCoordinates {f : X ≃ₜ X} (hf : IsSmaleSpace f) :
    HasCanonicalCoordinates f := by
  obtain ⟨ε, lam, br, hε, hlam, hcont, hidem, hassoc, _, huc, hue⟩ := hf
  intro η hη
  let r : ℝ := min (ε / 2) η
  have hr : 0 < r := lt_min (half_pos hε) hη
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hr_le_η : r ≤ η := min_le_right _ _
  obtain ⟨δ, hδ_pos, hδ_le, hbr_close⟩ := exists_bracket_dist_lt_of_compact hε hcont hidem hr
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (hδ_le.trans (min_le_right _ _)) hr_lt_ε
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  have hyx : dist y x < δ := dist_comm x y ▸ hxy
  have hxw : dist x (br x y) < r := (hbr_close x y hxy).1
  have hwy : dist (br x y) y < r := (hbr_close x y hxy).2
  have hyw' : dist y (br y x) < r := (hbr_close y x hyx).1
  have hw'x : dist (br y x) x < r := (hbr_close y x hyx).2
  have hbr_wx : br (br x y) x = x :=
    ((hassoc x y x (hxy.trans hδ_lt_ε) (hyx.trans hδ_lt_ε) (by simpa only [dist_self] using hε)
      ((dist_comm (br y x) x ▸ hw'x).trans hr_lt_ε)
      ((dist_comm x (br x y) ▸ hxw).trans hr_lt_ε)).2).trans (hidem x)
  have hbr_yw : br y (br x y) = y :=
    ((hassoc y x y (hyx.trans hδ_lt_ε) (hxy.trans hδ_lt_ε) (by simpa only [dist_self] using hε)
      ((dist_comm (br x y) y ▸ hwy).trans hr_lt_ε)
      ((dist_comm y (br y x) ▸ hyw').trans hr_lt_ε)).1).trans (hidem y)
  refine ⟨br x y, fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply]
      exact hxw.le.trans hr_le_η
    · rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate, dist_comm]
      have hc := huc x (br x y) x ((dist_comm x (br x y) ▸ hxw).trans hr_lt_ε)
        (by simpa only [dist_self] using hε) hbr_wx (hidem x) n hn
      have hlam_pow : lam ^ n ≤ 1 := pow_le_one₀ hlam.1.le hlam.2.le
      have hmul : lam ^ n * dist (br x y) x ≤ dist (br x y) x :=
        mul_le_of_le_one_left dist_nonneg hlam_pow
      exact (hc.trans hmul).trans ((dist_comm x (br x y) ▸ hxw).le.trans hr_le_η)
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
      exact (dist_comm (br x y) y ▸ hwy).le.trans hr_le_η
    · rw [← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
        homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate, dist_comm]
      have he := hue y (br x y) y ((dist_comm (br x y) y ▸ hwy).trans hr_lt_ε)
        (by simpa only [dist_self] using hε) hbr_yw (hidem y) n hn
      have hlam_pow : lam ^ n ≤ 1 := pow_le_one₀ hlam.1.le hlam.2.le
      have hmul : lam ^ n * dist (br x y) y ≤ dist (br x y) y :=
        mul_le_of_le_one_left dist_nonneg hlam_pow
      exact (he.trans hmul).trans (hwy.le.trans hr_le_η)

/-- Every compact Smale space has the two-sided shadowing property. -/
theorem IsSmaleSpace.hasTwoSidedShadowing {f : X ≃ₜ X} (hf : IsSmaleSpace f) :
    HasTwoSidedShadowing f :=
  hf.isTwoSidedExpansive.hasTwoSidedShadowing_iff_hasCanonicalCoordinates.mpr
    hf.hasCanonicalCoordinates

/-- Every compact Smale space is a topological Anosov homeomorphism. -/
theorem IsSmaleSpace.isTopologicalAnosov {f : X ≃ₜ X} (hf : IsSmaleSpace f) :
    IsTopologicalAnosov f :=
  ⟨hf.isTwoSidedExpansive, hf.hasTwoSidedShadowing⟩

/-- On a compact Smale space with two-sided expansivity constant `c`, every `ε > 0` satisfying
`2 * ε ≤ c` admits a Smale bracket scale pair `(ε, δ)`. -/
theorem IsSmaleSpace.exists_isSmaleBracketScale {c : ℝ} {f : X ≃ₜ X} (hf : IsSmaleSpace f)
    (hexp : IsTwoSidedExpansiveWith c f) {ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε ≤ c) :
    ∃ δ : ℝ, IsSmaleBracketScale f ε δ :=
  hf.isTopologicalAnosov.exists_isSmaleBracketScale hexp hε h2ε

end SmaleSpaceBridge

/-! ### 4. Shift realizations and nontrivial positive and negative witnesses -/

section ShiftSmaleHelpers

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

private lemma intNatEquiv_sub_nat {k : ℤ} (hk : k < 0) (n : ℕ) :
    intNatEquiv (k - (n : ℤ)) = intNatEquiv k + 2 * n := by
  cases k with
  | ofNat m => rw [Int.ofNat_eq_natCast] at hk; omega
  | negSucc m =>
    have hsub : Int.negSucc m - (n : ℤ) = Int.negSucc (m + n) := by omega
    rw [hsub]
    change 2 * (m + n) + 2 = (2 * m + 2) + 2 * n
    omega

private lemma intNatEquiv_add_nat {k : ℤ} (hk : 0 < k) (n : ℕ) :
    intNatEquiv (k + (n : ℤ)) = intNatEquiv k + 2 * n := by
  cases k with
  | ofNat m =>
    cases m with
    | zero => rw [Int.ofNat_eq_natCast] at hk; omega
    | succ r =>
      have hadd : Int.ofNat (r + 1) + (n : ℤ) = Int.ofNat ((r + n) + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hadd]
      change 2 * (r + n) + 1 = (2 * r + 1) + 2 * n
      omega
  | negSucc m => omega

private lemma dist_twoSidedShift_lt_one_iff {x y : ℤ → A} :
    @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist x y < 1 ↔ x 0 = y 0 := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let _ : MetricSpace (ℤ → A) := twoSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  refine ⟨fun hlt ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne
    have hφ : φ x 0 ≠ φ y 0 := by simpa only [φ, intNatEquiv_symm_zero] using hne
    have hfd : PiNat.firstDiff (φ x) (φ y) = 0 :=
      Nat.eq_zero_of_le_zero (not_lt.mp fun hpos ↦ hφ (PiNat.apply_eq_of_lt_firstDiff hpos))
    have hd : dist x y = 1 := by
      change dist (φ x) (φ y) = 1
      rw [PiNat.dist_eq_of_ne (fun h ↦ hφ (congrFun h 0)), hfd, pow_zero]
    linarith
  · have hcyl : φ x ∈ PiNat.cylinder (φ y) 1 := by
      rw [PiNat.mem_cylinder_iff]; intro m hm
      obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      simpa only [φ, intNatEquiv_symm_zero] using h0
    have hle : dist x y ≤ (1 / 2 : ℝ) ^ 1 := by
      change dist (φ x) (φ y) ≤ (1 / 2 : ℝ) ^ 1
      exact PiNat.mem_cylinder_iff_dist_le.mp hcyl
    linarith

private lemma dist_twoSidedShift_iterate_of_nonneg_eq {y z : ℤ → A}
    (heq : ∀ k : ℤ, 0 ≤ k → y k = z k) (n : ℕ) :
    @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist
        ((⇑(twoSidedShift A))^[n] y) ((⇑(twoSidedShift A))^[n] z) ≤
      (1 / 4 : ℝ) ^ n * @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist y z := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let _ : MetricSpace (ℤ → A) := twoSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun w m ↦ w (intNatEquiv.symm m)
  by_cases hyz : y = z
  · subst hyz; simp
  · have hφne : φ y ≠ φ z := fun h ↦ hyz (funext fun k ↦ by
      have hk := congrFun h (intNatEquiv k)
      simpa only [φ, Equiv.symm_apply_apply] using hk)
    set d : ℕ := PiNat.firstDiff (φ y) (φ z)
    have hd_dist : dist y z = (1 / 2 : ℝ) ^ d := by
      change dist (φ y) (φ z) = (1 / 2 : ℝ) ^ d
      exact PiNat.dist_eq_of_ne hφne
    have hcyl : φ ((⇑(twoSidedShift A))^[n] y) ∈
        PiNat.cylinder (φ ((⇑(twoSidedShift A))^[n] z)) (d + 2 * n) := by
      rw [PiNat.mem_cylinder_iff]; intro m hm
      dsimp only [φ]
      rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
      set j : ℤ := intNatEquiv.symm m
      by_cases hj : 0 ≤ j + (n : ℤ)
      · exact heq (j + (n : ℤ)) hj
      · have hlt : j + (n : ℤ) < 0 := lt_of_not_ge hj
        have hm_eq : m = intNatEquiv (j + (n : ℤ)) + 2 * n := by
          have hsub := intNatEquiv_sub_nat hlt n
          rw [add_sub_cancel_right] at hsub
          simpa only [j, Equiv.apply_symm_apply] using hsub
        have hlt_d : intNatEquiv (j + (n : ℤ)) < d := by omega
        have heq_fd := PiNat.apply_eq_of_lt_firstDiff hlt_d
        simpa only [φ, Equiv.symm_apply_apply] using heq_fd
    have hle : dist ((⇑(twoSidedShift A))^[n] y) ((⇑(twoSidedShift A))^[n] z) ≤
        (1 / 2 : ℝ) ^ (d + 2 * n) := by
      change dist (φ ((⇑(twoSidedShift A))^[n] y)) (φ ((⇑(twoSidedShift A))^[n] z)) ≤ _
      exact PiNat.mem_cylinder_iff_dist_le.mp hcyl
    rw [hd_dist]
    calc dist ((⇑(twoSidedShift A))^[n] y) ((⇑(twoSidedShift A))^[n] z)
        ≤ (1 / 2 : ℝ) ^ (d + 2 * n) := hle
      _ = (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ d := by
          rw [pow_add, pow_mul, mul_comm]; norm_num

private lemma dist_twoSidedShift_symm_iterate_of_nonpos_eq {y z : ℤ → A}
    (heq : ∀ k : ℤ, k ≤ 0 → y k = z k) (n : ℕ) :
    @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist
        ((⇑(twoSidedShift A).symm)^[n] y) ((⇑(twoSidedShift A).symm)^[n] z) ≤
      (1 / 4 : ℝ) ^ n * @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist y z := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let _ : MetricSpace (ℤ → A) := twoSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun w m ↦ w (intNatEquiv.symm m)
  by_cases hyz : y = z
  · subst hyz; simp
  · have hφne : φ y ≠ φ z := fun h ↦ hyz (funext fun k ↦ by
      have hk := congrFun h (intNatEquiv k)
      simpa only [φ, Equiv.symm_apply_apply] using hk)
    set d : ℕ := PiNat.firstDiff (φ y) (φ z)
    have hd_dist : dist y z = (1 / 2 : ℝ) ^ d := by
      change dist (φ y) (φ z) = (1 / 2 : ℝ) ^ d
      exact PiNat.dist_eq_of_ne hφne
    have hsymm_it : ∀ (w : ℤ → A) (k : ℤ), (⇑(twoSidedShift A).symm)^[n] w k = w (k - (n : ℤ)) :=
      fun w k ↦ by
        rw [← homeomorph_zpow_natCast_eq_iterate, homeomorph_symm_zpow_apply,
          twoSidedShift_zpow_apply, sub_eq_add_neg]
    have hcyl : φ ((⇑(twoSidedShift A).symm)^[n] y) ∈
        PiNat.cylinder (φ ((⇑(twoSidedShift A).symm)^[n] z)) (d + 2 * n) := by
      rw [PiNat.mem_cylinder_iff]; intro m hm
      dsimp only [φ]
      rw [hsymm_it, hsymm_it]
      set j : ℤ := intNatEquiv.symm m
      by_cases hj : j - (n : ℤ) ≤ 0
      · exact heq (j - (n : ℤ)) hj
      · have hpos : 0 < j - (n : ℤ) := lt_of_not_ge hj
        have hm_eq : m = intNatEquiv (j - (n : ℤ)) + 2 * n := by
          have hadd := intNatEquiv_add_nat hpos n
          rw [sub_add_cancel] at hadd
          simpa only [j, Equiv.apply_symm_apply] using hadd
        have hlt_d : intNatEquiv (j - (n : ℤ)) < d := by omega
        have heq_fd := PiNat.apply_eq_of_lt_firstDiff hlt_d
        simpa only [φ, Equiv.symm_apply_apply] using heq_fd
    have hle : dist ((⇑(twoSidedShift A).symm)^[n] y) ((⇑(twoSidedShift A).symm)^[n] z) ≤
        (1 / 2 : ℝ) ^ (d + 2 * n) := by
      change dist (φ ((⇑(twoSidedShift A).symm)^[n] y)) (φ ((⇑(twoSidedShift A).symm)^[n] z)) ≤ _
      exact PiNat.mem_cylinder_iff_dist_le.mp hcyl
    rw [hd_dist]
    calc dist ((⇑(twoSidedShift A).symm)^[n] y) ((⇑(twoSidedShift A).symm)^[n] z)
        ≤ (1 / 2 : ℝ) ^ (d + 2 * n) := hle
      _ = (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ d := by
          rw [pow_add, pow_mul, mul_comm]; norm_num

end ShiftSmaleHelpers

section ShiftSmaleTheorems

attribute [local instance] twoSidedShiftMetricSpace in
/-- Over any discrete alphabet `A`, the bilateral full shift `twoSidedShift A` equipped with
`twoSidedShiftMetricSpace A` is a Smale space (with scale `1` and contraction factor `1 / 4`). -/
theorem isSmaleSpace_twoSidedShift (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    IsSmaleSpace (twoSidedShift A) := by
  let br : (ℤ → A) → (ℤ → A) → (ℤ → A) := fun x y k ↦ if 0 ≤ k then x k else y k
  refine ⟨1, 1 / 4, br, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_pi fun k ↦ by
      by_cases hk : 0 ≤ k <;> simp only [br, hk, ite_true, ite_false]
      · exact (continuous_apply k).comp continuous_fst
      · exact (continuous_apply k).comp continuous_snd).continuousOn
  · intro x; funext k; dsimp only [br]; split_ifs <;> rfl
  · intro x y z _ _ _ _ _
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;> dsimp only [br] <;> split_ifs <;> rfl
  · intro x y hxy _
    have h0 : x 0 = y 0 := dist_twoSidedShift_lt_one_iff.mp hxy
    funext k; dsimp only [br, twoSidedShift_apply]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left hk0, ite_eq_left (by omega : 0 ≤ k + 1)]
    · by_cases hk1 : 0 ≤ k + 1
      · obtain rfl : k = -1 := by omega
        rw [ite_eq_right hk0, ite_eq_left hk1, show (-1 : ℤ) + 1 = 0 by omega, h0]
      · rw [ite_eq_right hk0, ite_eq_right hk1]
  · intro x y z _ _ hby hbz n _
    refine dist_twoSidedShift_iterate_of_nonneg_eq (fun k hk ↦ ?_) n
    have hyk : y k = x k := by simpa only [br, hk, ite_true] using congrFun hby k
    have hzk : z k = x k := by simpa only [br, hk, ite_true] using congrFun hbz k
    exact hyk.trans hzk.symm
  · intro x y z hxy hxz hby hbz n _
    have hy0 : x 0 = y 0 := dist_twoSidedShift_lt_one_iff.mp hxy
    have hz0 : x 0 = z 0 := dist_twoSidedShift_lt_one_iff.mp hxz
    refine dist_twoSidedShift_symm_iterate_of_nonpos_eq (fun k hk ↦ ?_) n
    rcases lt_or_eq_of_le hk with hlt | rfl
    · have hnot : ¬ (0 : ℤ) ≤ k := by omega
      have hyk : y k = x k := by simpa only [br, hnot, ite_false] using congrFun hby k
      have hzk : z k = x k := by simpa only [br, hnot, ite_false] using congrFun hbz k
      exact hyk.trans hzk.symm
    · exact hy0.symm.trans hz0

/-- The bilateral full `2`-shift `twoSidedShift (Fin 2)` is a Smale space. -/
theorem isSmaleSpace_twoSidedShift_fin_two :
    @IsSmaleSpace (ℤ → Fin 2) (twoSidedShiftMetricSpace (Fin 2)) (twoSidedShift (Fin 2)) :=
  isSmaleSpace_twoSidedShift (Fin 2)

attribute [local instance] twoSidedMarkovMetricSpace in
/-- Over any discrete alphabet `A`, every two-sided topological Markov shift
`twoSidedMarkovShift T` equipped with `twoSidedMarkovMetricSpace T` is a Smale space. -/
theorem isSmaleSpace_twoSidedMarkovShift {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (T : A → A → Prop) :
    IsSmaleSpace (twoSidedMarkovShift T) := by
  classical
  let br : TwoSidedMarkovSpace T → TwoSidedMarkovSpace T → TwoSidedMarkovSpace T := fun x y ↦
    if h0 : x.1 0 = y.1 0 then
      ⟨fun k ↦ if 0 ≤ k then x.1 k else y.1 k, by
        rw [mem_twoSidedMarkovSet_iff, isTwoSidedMarkovAdmissible_iff]; intro k
        by_cases hk0 : 0 ≤ k
        · rw [ite_eq_left hk0, ite_eq_left (by omega : 0 ≤ k + 1)]; exact x.2 k
        · by_cases hk1 : 0 ≤ k + 1
          · obtain rfl : k = -1 := by omega
            rw [ite_eq_right hk0, ite_eq_left hk1, show (-1 : ℤ) + 1 = 0 by omega, h0]
            exact y.2 (-1)
          · rw [ite_eq_right hk0, ite_eq_right hk1]; exact y.2 k⟩
    else x
  have hdist_lt : ∀ x y : TwoSidedMarkovSpace T, dist x y < 1 ↔ x.1 0 = y.1 0 :=
    fun x y ↦ dist_twoSidedShift_lt_one_iff
  have hbr_val : ∀ {x y : TwoSidedMarkovSpace T}, x.1 0 = y.1 0 →
      ∀ k : ℤ, (br x y).1 k = if 0 ≤ k then x.1 k else y.1 k := fun h0 k ↦ by
    simp only [br, h0, ↓reduceDIte]
  refine ⟨1, 1 / 4, br, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous (fun p : ↥{p : TwoSidedMarkovSpace T × TwoSidedMarkovSpace T |
        dist p.1 p.2 < 1} ↦ (br p.1.1 p.1.2).1) := by
      have heq : (fun p : ↥{p : TwoSidedMarkovSpace T × TwoSidedMarkovSpace T |
          dist p.1 p.2 < 1} ↦ (br p.1.1 p.1.2).1) =
          fun p k ↦ if 0 ≤ k then p.1.1.1 k else p.1.2.1 k :=
        funext fun p ↦ funext fun k ↦ hbr_val ((hdist_lt p.1.1 p.1.2).mp p.2) k
      rw [heq]; refine continuous_pi fun k ↦ ?_
      by_cases hk : 0 ≤ k <;> simp only [hk, ite_true, ite_false]
      · exact (continuous_apply k).comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))
      · exact (continuous_apply k).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))
    exact Continuous.subtype_mk hval _
  · intro x; apply Subtype.ext; funext k; rw [hbr_val rfl]; split_ifs <;> rfl
  · intro x y z hxy hyz hxz _ _
    have h0xy : x.1 0 = y.1 0 := (hdist_lt x y).mp hxy
    have h0yz : y.1 0 = z.1 0 := (hdist_lt y z).mp hyz
    have h0xz : x.1 0 = z.1 0 := h0xy.trans h0yz
    have h0x_yz : x.1 0 = (br y z).1 0 := by rw [hbr_val h0yz, ite_eq_left le_rfl, h0xy]
    have h0xy_z : (br x y).1 0 = z.1 0 := by rw [hbr_val h0xy, ite_eq_left le_rfl, h0xz]
    refine ⟨Subtype.ext (funext fun k ↦ ?_), Subtype.ext (funext fun k ↦ ?_)⟩
    · rw [hbr_val h0x_yz, hbr_val h0yz, hbr_val h0xz]; split_ifs <;> rfl
    · rw [hbr_val h0xy_z, hbr_val h0xy, hbr_val h0xz]; split_ifs <;> rfl
  · intro x y hxy hfxy
    have h0 : x.1 0 = y.1 0 := (hdist_lt x y).mp hxy
    have h1 : (twoSidedMarkovShift T x).1 0 = (twoSidedMarkovShift T y).1 0 :=
      (hdist_lt _ _).mp hfxy
    apply Subtype.ext; funext k
    rw [hbr_val h1, twoSidedMarkovShift_coe_apply, twoSidedMarkovShift_coe_apply,
      twoSidedMarkovShift_coe_apply, hbr_val h0]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left hk0, ite_eq_left (by omega : 0 ≤ k + 1)]
    · by_cases hk1 : 0 ≤ k + 1
      · obtain rfl : k = -1 := by omega
        rw [ite_eq_right hk0, ite_eq_left hk1, show (-1 : ℤ) + 1 = 0 by omega, h0]
      · rw [ite_eq_right hk0, ite_eq_right hk1]
  · intro x y z hyx hzx hby hbz n _
    have h0y : y.1 0 = x.1 0 := (hdist_lt y x).mp hyx
    have h0z : z.1 0 = x.1 0 := (hdist_lt z x).mp hzx
    have hiter : ∀ w : TwoSidedMarkovSpace T,
        ((⇑(twoSidedMarkovShift T))^[n] w).1 = (⇑(twoSidedShift A))^[n] w.1 := fun w ↦
      funext fun k ↦ by rw [twoSidedMarkovShift_iterate_coe_apply, twoSidedShift_iterate_apply]
    change @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist
        ((⇑(twoSidedMarkovShift T))^[n] y).1 ((⇑(twoSidedMarkovShift T))^[n] z).1 ≤
      (1 / 4 : ℝ) ^ n * @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist y.1 z.1
    rw [hiter y, hiter z]
    refine dist_twoSidedShift_iterate_of_nonneg_eq (fun k hk ↦ ?_) n
    have hyk : y.1 k = x.1 k := by
      have h := congrFun (congrArg Subtype.val hby) k
      simpa only [hbr_val h0y, hk, ite_true] using h
    have hzk : z.1 k = x.1 k := by
      have h := congrFun (congrArg Subtype.val hbz) k
      simpa only [hbr_val h0z, hk, ite_true] using h
    exact hyk.trans hzk.symm
  · intro x y z hxy hxz hby hbz n _
    have h0y : x.1 0 = y.1 0 := (hdist_lt x y).mp hxy
    have h0z : x.1 0 = z.1 0 := (hdist_lt x z).mp hxz
    have hiter : ∀ w : TwoSidedMarkovSpace T,
        ((⇑(twoSidedMarkovShift T).symm)^[n] w).1 = (⇑(twoSidedShift A).symm)^[n] w.1 := fun w ↦
      funext fun k ↦ by
        rw [← homeomorph_zpow_natCast_eq_iterate, homeomorph_symm_zpow_apply,
          twoSidedMarkovShift_zpow_coe_apply, ← homeomorph_zpow_natCast_eq_iterate,
          homeomorph_symm_zpow_apply, twoSidedShift_zpow_apply]
    change @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist
        ((⇑(twoSidedMarkovShift T).symm)^[n] y).1 ((⇑(twoSidedMarkovShift T).symm)^[n] z).1 ≤
      (1 / 4 : ℝ) ^ n * @dist (ℤ → A) (twoSidedShiftMetricSpace A).toDist y.1 z.1
    rw [hiter y, hiter z]
    refine dist_twoSidedShift_symm_iterate_of_nonpos_eq (fun k hk ↦ ?_) n
    rcases lt_or_eq_of_le hk with hlt | rfl
    · have hnot : ¬ (0 : ℤ) ≤ k := by omega
      have hyk : y.1 k = x.1 k := by
        have h := congrFun (congrArg Subtype.val hby) k
        simpa only [hbr_val h0y, hnot, ite_false] using h
      have hzk : z.1 k = x.1 k := by
        have h := congrFun (congrArg Subtype.val hbz) k
        simpa only [hbr_val h0z, hnot, ite_false] using h
      exact hyk.trans hzk.symm
    · exact h0y.symm.trans h0z

end ShiftSmaleTheorems

section NonVacuityWitnesses

/-- On any nontrivial compact connected metric space, the identity homeomorphism is not a Smale
space. -/
theorem not_isSmaleSpace_refl {M : Type*} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [Nontrivial M] : ¬ IsSmaleSpace (Homeomorph.refl M) :=
  fun hf ↦ not_isTwoSidedExpansive_refl hf.isTwoSidedExpansive

/-- The identity homeomorphism on the compact unit interval `[0, 1]` is not a Smale space. -/
theorem not_isSmaleSpace_refl_Icc : ¬ IsSmaleSpace (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) := by
  have _ : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  exact not_isSmaleSpace_refl

/-- Non-vacuity witness: there exists a nontrivial compact metric space carrying a Smale space
homeomorphism (realized by `twoSidedShift (Fin 2)`). -/
theorem exists_nontrivial_isSmaleSpace :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ f : X ≃ₜ X, IsSmaleSpace f :=
  ⟨ℤ → Fin 2, twoSidedShiftMetricSpace (Fin 2), inferInstance,
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ Fin.zero_ne_one (congrFun h 0)⟩,
    twoSidedShift (Fin 2), isSmaleSpace_twoSidedShift_fin_two⟩

/-- Non-tautology witness: there exists a nontrivial compact connected metric space carrying a
homeomorphism that is not a Smale space (`Homeomorph.refl (Set.Icc (0 : ℝ) 1)`). -/
theorem exists_nontrivial_not_isSmaleSpace :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ f : X ≃ₜ X, ¬ IsSmaleSpace f :=
  ⟨Set.Icc (0 : ℝ) 1, inferInstance, inferInstance,
    ⟨⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
    Homeomorph.refl (Set.Icc (0 : ℝ) 1), not_isSmaleSpace_refl_Icc⟩

attribute [local instance] twoSidedShiftMetricSpace in
/-- Negative witness for `Dynamics.IsSResolving`: the constant map from `(ℤ → Fin 2, σ)` to
`(Unit ⊕ Unit, id)` is a semiconjugacy that fails to be `s`-resolving. -/
theorem not_isSResolving_const_twoSidedShift_fin_two :
    ¬ IsSResolving (twoSidedShift (Fin 2)) (Homeomorph.refl (Unit ⊕ Unit))
      (fun _ : ℤ → Fin 2 ↦ Sum.inl ()) := by
  rintro ⟨_, hinj⟩
  let x : ℤ → Fin 2 := fun _ ↦ 0
  let y : ℤ → Fin 2 := fun k ↦ if 0 ≤ k then 0 else 1
  have hy_mem : y ∈ stableSet (twoSidedShift (Fin 2)) x := by
    rw [mem_stableSet_iff]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (dist x y))
    rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    exact dist_twoSidedShift_iterate_of_nonneg_eq
      (fun k hk ↦ by dsimp [x, y]; rw [ite_eq_left hk]) n
  have hxy : y = x := hinj x hy_mem (mem_stableSet_self _ x) rfl
  have hval : (if (0 : ℤ) ≤ -1 then (0 : Fin 2) else 1) = 0 := congrFun hxy (-1)
  rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -1)] at hval
  exact Fin.zero_ne_one hval.symm

attribute [local instance] twoSidedShiftMetricSpace in
/-- Negative witness for `Dynamics.IsUResolving`: the constant map from `(ℤ → Fin 2, σ)` to
`(Unit ⊕ Unit, id)` is a semiconjugacy that fails to be `u`-resolving. -/
theorem not_isUResolving_const_twoSidedShift_fin_two :
    ¬ IsUResolving (twoSidedShift (Fin 2)) (Homeomorph.refl (Unit ⊕ Unit))
      (fun _ : ℤ → Fin 2 ↦ Sum.inl ()) := by
  rintro ⟨_, hinj⟩
  let x : ℤ → Fin 2 := fun _ ↦ 0
  let y : ℤ → Fin 2 := fun k ↦ if k ≤ 0 then 0 else 1
  have hy_mem : y ∈ unstableSet (twoSidedShift (Fin 2)) x := by
    rw [mem_unstableSet_iff]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (dist x y))
    rw [← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    exact dist_twoSidedShift_symm_iterate_of_nonpos_eq
      (fun k hk ↦ by dsimp [x, y]; rw [ite_eq_left hk]) n
  have hxy : y = x := hinj x hy_mem (mem_unstableSet_self _ x) rfl
  have hval : (if (1 : ℤ) ≤ 0 then (0 : Fin 2) else 1) = 0 := congrFun hxy 1
  rw [ite_eq_right (by omega : ¬ (1 : ℤ) ≤ 0)] at hval
  exact Fin.zero_ne_one hval.symm

/-- Positive non-vacuity witness for `Dynamics.IsSResolving` on nontrivial compact spaces. -/
theorem exists_nontrivial_isSResolving :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ (f : X ≃ₜ X) (π : X → X), IsSResolving f f π :=
  ⟨ℤ → Fin 2, twoSidedShiftMetricSpace (Fin 2), inferInstance,
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ Fin.zero_ne_one (congrFun h 0)⟩,
    twoSidedShift (Fin 2), id,
    @isSResolving_id (ℤ → Fin 2) (twoSidedShiftMetricSpace (Fin 2)).toPseudoMetricSpace
      (twoSidedShift (Fin 2))⟩

/-- Negative witness for `Dynamics.IsSResolving` on nontrivial compact spaces. -/
theorem exists_nontrivial_not_isSResolving :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : TopologicalSpace Y),
      CompactSpace X ∧ Nontrivial X ∧ Nontrivial Y ∧
      ∃ (f : X ≃ₜ X) (g : Y ≃ₜ Y) (π : X → Y),
        Function.Semiconj π f g ∧ ¬ IsSResolving f g π :=
  ⟨ℤ → Fin 2, Unit ⊕ Unit, twoSidedShiftMetricSpace (Fin 2), inferInstance, inferInstance,
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ Fin.zero_ne_one (congrFun h 0)⟩,
    ⟨Sum.inl (), Sum.inr (), by simp⟩,
    twoSidedShift (Fin 2), Homeomorph.refl (Unit ⊕ Unit), fun _ ↦ Sum.inl (),
    fun _ ↦ rfl, not_isSResolving_const_twoSidedShift_fin_two⟩

/-- Positive non-vacuity witness for `Dynamics.IsUResolving` on nontrivial compact spaces. -/
theorem exists_nontrivial_isUResolving :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ (f : X ≃ₜ X) (π : X → X), IsUResolving f f π :=
  ⟨ℤ → Fin 2, twoSidedShiftMetricSpace (Fin 2), inferInstance,
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ Fin.zero_ne_one (congrFun h 0)⟩,
    twoSidedShift (Fin 2), id,
    @isUResolving_id (ℤ → Fin 2) (twoSidedShiftMetricSpace (Fin 2)).toPseudoMetricSpace
      (twoSidedShift (Fin 2))⟩

/-- Negative witness for `Dynamics.IsUResolving` on nontrivial compact spaces. -/
theorem exists_nontrivial_not_isUResolving :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : TopologicalSpace Y),
      CompactSpace X ∧ Nontrivial X ∧ Nontrivial Y ∧
      ∃ (f : X ≃ₜ X) (g : Y ≃ₜ Y) (π : X → Y),
        Function.Semiconj π f g ∧ ¬ IsUResolving f g π :=
  ⟨ℤ → Fin 2, Unit ⊕ Unit, twoSidedShiftMetricSpace (Fin 2), inferInstance, inferInstance,
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ Fin.zero_ne_one (congrFun h 0)⟩,
    ⟨Sum.inl (), Sum.inr (), by simp⟩,
    twoSidedShift (Fin 2), Homeomorph.refl (Unit ⊕ Unit), fun _ ↦ Sum.inl (),
    fun _ ↦ rfl, not_isUResolving_const_twoSidedShift_fin_two⟩

end NonVacuityWitnesses

end Dynamics
