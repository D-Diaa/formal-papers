module

public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.Dynamics.IntervalMap.Sharkovskii

import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Continuous Degree-One Circle Map Lifts, Monotone Envelopes, and Modified Rotation Points

Foundational definitions and APIs for continuous degree-one circle maps on
$\mathbb{S} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`):
- The uniform sup-metric space $\mathcal{L}_1$ (`PaperLib.Dynamics.CircleDeg1Map`), monoid/lattice
  operations, translations, induced circle maps, and bridges with `CircleDeg1Lift`.
- Rotation numbers/sets (`PaperLib.Dynamics.upperRotNum`, `PaperLib.Dynamics.lowerRotNum`,
  `PaperLib.Dynamics.HasRotNum`, `PaperLib.Dynamics.rotNum`, `PaperLib.Dynamics.upperRotSet`,
  `PaperLib.Dynamics.lowerRotSet`, `PaperLib.Dynamics.rotSet`).
- Monotone envelopes $F_\ell, F_u$ (`PaperLib.Dynamics.CircleDeg1Map.lowerBoundMap`,
  `PaperLib.Dynamics.CircleDeg1Map.upperBoundMap`), constancy loci
  (`PaperLib.Dynamics.constancyLocus`), and water-level maps $F_\mu$
  (`PaperLib.Dynamics.CircleDeg1Map.waterLevelMap`).
- Lifted cycles (`PaperLib.Dynamics.IsLiftedCycle`), Sharkovsky prongs
  (`PaperLib.Dynamics.ModifiedRotProng`), modified rotation space $\mathbb{M}$
  (`PaperLib.Dynamics.ModifiedRotPoint`), tail membership
  (`PaperLib.Dynamics.ModifiedRotProng.MemTail`), modified convex hull
  (`PaperLib.Dynamics.mrpConvexHull`), modified rotation set (`PaperLib.Dynamics.mrpSet`), and
  concrete non-vacuity and sharpness witnesses.

## Main definitions

- `PaperLib.Dynamics.CircleDeg1Map`, `PaperLib.Dynamics.CircleDeg1Map.toCircle`,
  `PaperLib.Dynamics.CircleDeg1Map.instMetricSpace`,
  `PaperLib.Dynamics.CircleDeg1Map.toCircleDeg1Lift`,
  `PaperLib.Dynamics.CircleDeg1Lift.toCircleDeg1Map`.
- `PaperLib.Dynamics.upperRotNum`, `PaperLib.Dynamics.lowerRotNum`, `PaperLib.Dynamics.HasRotNum`,
  `PaperLib.Dynamics.rotNum`, `PaperLib.Dynamics.upperRotSet`, `PaperLib.Dynamics.lowerRotSet`,
  `PaperLib.Dynamics.rotSet`.
- `PaperLib.Dynamics.CircleDeg1Map.lowerBoundMap`, `PaperLib.Dynamics.CircleDeg1Map.upperBoundMap`,
  `PaperLib.Dynamics.constancyLocus`, `PaperLib.Dynamics.CircleDeg1Map.waterLevelMap`.
- `PaperLib.Dynamics.IsLiftedCycle`, `PaperLib.Dynamics.ModifiedRotProng`,
  `PaperLib.Dynamics.ModifiedRotPoint`, `PaperLib.Dynamics.ModifiedRotProng.MemTail`,
  `PaperLib.Dynamics.mrpConvexHull`, `PaperLib.Dynamics.mrpSet`.

## Main results

- `PaperLib.Dynamics.CircleDeg1Map.hasRotNum_iff_upperRotNum_eq_lowerRotNum`,
  `PaperLib.Dynamics.CircleDeg1Map.dist_lowerBoundMap_le`,
  `PaperLib.Dynamics.CircleDeg1Map.dist_upperBoundMap_le`,
  `PaperLib.Dynamics.CircleDeg1Map.lowerBoundLift_translationNumber_le_lowerRotNum`,
  `PaperLib.Dynamics.CircleDeg1Map.upperRotNum_le_upperBoundLift_translationNumber`.
- `PaperLib.Dynamics.isOpen_constancyLocus`,
  `PaperLib.Dynamics.connectedComponentIn_constancyLocus_eq_Ioo`,
  `PaperLib.Dynamics.CircleDeg1Map.dist_waterLevelMap_le`.
- `PaperLib.Dynamics.ModifiedRotProng.fin_le_fin_iff_sharkovskiiLe`,
  `PaperLib.Dynamics.ModifiedRotProng.memTail_iff_le`, `PaperLib.Dynamics.mrpConvexHull_idem`,
  `PaperLib.Dynamics.CircleDeg1Map.isLiftedCycle_iff_minimalPeriod`,
  `PaperLib.Dynamics.CircleDeg1Map.rotNum_of_isLiftedCycle`.

## References

- L. Alsedà, J. Llibre, and M. Misiurewicz, *Combinatorial Dynamics and Entropy in Dimension One*,
  2nd ed., Advanced Series in Nonlinear Dynamics 5, World Scientific, 2000, doi:10.1142/4205.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511809187.
- R. Ito, *Rotation sets are closed*, Math. Proc. Cambridge Philos. Soc. 89 (1981), 107–111,
  doi:10.1017/s0305004100057984.

## Tags

circle map, degree-one lift, rotation number, rotation set, monotone envelope, constancy locus,
water-level map, Sharkovsky prong, modified rotation point
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics Filter Function Set
open scoped Topology

section CircleDeg1Map

/-- Continuous degree-one lift $F : \mathbb{R} \to \mathbb{R}$ satisfying $F(x + 1) = F(x) + 1$
for all $x \in \mathbb{R}$ (the space $\mathcal{L}_1$). -/
structure CircleDeg1Map : Type where
  /-- Underlying real-valued lift map $F : \mathbb{R} \to \mathbb{R}$. -/
  toFun : ℝ → ℝ
  /-- Continuity of the lift map $F$. -/
  continuous' : Continuous toFun
  /-- Degree-one equivariance $F(x + 1) = F(x) + 1$. -/
  map_add_one' : ∀ x : ℝ, toFun (x + 1) = toFun x + 1

namespace CircleDeg1Map

instance instFunLike : FunLike CircleDeg1Map ℝ ℝ where
  coe F := F.toFun; coe_injective F G h := by cases F; cases G; congr

instance instContinuousMapClass : ContinuousMapClass CircleDeg1Map ℝ ℝ where
  map_continuous F := F.continuous'

@[simp, grind =] lemma coe_mk (f : ℝ → ℝ) (hf : Continuous f)
    (h1 : ∀ x : ℝ, f (x + 1) = f x + 1) : ⇑(mk f hf h1) = f := by rfl

/-- Pointwise extensionality for `CircleDeg1Map`. -/
@[ext] theorem ext ⦃F G : CircleDeg1Map⦄ (h : ∀ x : ℝ, F x = G x) : F = G := DFunLike.ext F G h

/-- Continuity of a `CircleDeg1Map`. -/
protected theorem continuous (F : CircleDeg1Map) : Continuous F := F.continuous'

@[simp, grind =] theorem map_add_one (F : CircleDeg1Map) (x : ℝ) : F (x + 1) = F x + 1 :=
  F.map_add_one' x

@[simp, grind =] theorem map_add_int (F : CircleDeg1Map) (x : ℝ) (k : ℤ) :
    F (x + k) = F x + k := by simpa using AddCircle.lift_add_int_mul (T := 1) F.map_add_one x k

@[simp, grind =] theorem map_sub_int (F : CircleDeg1Map) (x : ℝ) (k : ℤ) :
    F (x - k) = F x - k := by simpa [sub_eq_add_neg] using F.map_add_int x (-k)

/-- Composition monoid structure on `CircleDeg1Map` with identity `1`. -/
instance instMonoid : Monoid CircleDeg1Map where
  mul F G := ⟨F ∘ G, F.continuous.comp G.continuous, fun x ↦ by simp⟩
  one := ⟨id, continuous_id, fun _ ↦ rfl⟩
  mul_one _ := rfl; one_mul _ := rfl; mul_assoc _ _ _ := rfl

/-- Default inhabitant `1` of `CircleDeg1Map`. -/
instance instInhabited : Inhabited CircleDeg1Map := ⟨1⟩

@[simp, grind =] lemma coe_one : ⇑(1 : CircleDeg1Map) = id := by rfl

@[simp, grind =] lemma coe_mul (F G : CircleDeg1Map) : ⇑(F * G) = F ∘ G := by rfl

@[simp, grind =] lemma mul_apply (F G : CircleDeg1Map) (x : ℝ) : (F * G) x = F (G x) := by rfl

@[simp, grind =] theorem coe_pow (F : CircleDeg1Map) : ∀ n : ℕ, ⇑(F ^ n) = F^[n]
  | 0 => rfl
  | n + 1 => by simp [coe_pow F n, pow_succ]

/-- Pointwise lattice structure on `CircleDeg1Map`. -/
noncomputable instance instLattice : Lattice CircleDeg1Map where
  le F G := ∀ x : ℝ, F x ≤ G x
  le_refl _ _ := le_rfl; le_trans _ _ _ h12 h23 x := (h12 x).trans (h23 x)
  le_antisymm _ _ h12 h21 := ext fun x ↦ le_antisymm (h12 x) (h21 x)
  sup F G := ⟨fun x ↦ max (F x) (G x), F.continuous.max G.continuous,
    fun x ↦ by simp [max_add_add_right]⟩
  le_sup_left _ _ _ := le_max_left _ _; le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h1 h2 x := max_le (h1 x) (h2 x)
  inf F G := ⟨fun x ↦ min (F x) (G x), F.continuous.min G.continuous,
    fun x ↦ by simp [min_add_add_right]⟩
  inf_le_left _ _ _ := min_le_left _ _; inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h1 h2 x := le_min (h1 x) (h2 x)

@[simp, grind =] lemma sup_apply (F G : CircleDeg1Map) (x : ℝ) :
    (F ⊔ G) x = max (F x) (G x) := by rfl

@[simp, grind =] lemma inf_apply (F G : CircleDeg1Map) (x : ℝ) :
    (F ⊓ G) x = min (F x) (G x) := by rfl

/-- Rigid translation $x \mapsto \alpha + x$ in `CircleDeg1Map`. -/
def translate (α : ℝ) : CircleDeg1Map :=
  ⟨fun x ↦ α + x, continuous_const.add continuous_id, fun x ↦ by ring⟩

@[simp, grind =] lemma translate_apply (α x : ℝ) : translate α x = α + x := by rfl

@[simp, grind =] theorem translate_iterate (α : ℝ) (n : ℕ) (x : ℝ) :
    (translate α)^[n] x = (n : ℝ) * α + x := by
  induction n with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, translate_apply]; push_cast; ring

/-- Constant vertical shift $x \mapsto F(x) + c$ of a `CircleDeg1Map`. -/
def addConst (F : CircleDeg1Map) (c : ℝ) : CircleDeg1Map :=
  ⟨fun x ↦ F x + c, F.continuous.add continuous_const, fun x ↦ by rw [F.map_add_one]; ring⟩

@[simp, grind =] lemma addConst_apply (F : CircleDeg1Map) (c x : ℝ) :
    F.addConst c x = F x + c := by rfl

/-- Reflection conjugate $x \mapsto -F(-x)$ of a `CircleDeg1Map`. -/
def negLift (F : CircleDeg1Map) : CircleDeg1Map :=
  ⟨fun x ↦ -F (-x), (F.continuous.comp continuous_neg).neg, fun x ↦ by
    have h := F.map_add_one (-x - 1)
    rw [show -x - 1 + 1 = -x by ring] at h; rw [show -(x + 1) = -x - 1 by ring]; linarith⟩

@[simp, grind =] lemma negLift_apply (F : CircleDeg1Map) (x : ℝ) : F.negLift x = -F (-x) := by rfl

/-- Quotient projection $x \mapsto e(F(x))$ of a `CircleDeg1Map` is $1$-periodic. -/
theorem periodic_coe_toCircle (F : CircleDeg1Map) :
    Periodic (fun x : ℝ ↦ (F x : UnitAddCircle)) 1 := fun x ↦ by
  dsimp; rw [F.map_add_one, AddCircle.coe_add_period]

/-- Circle map on `UnitAddCircle` induced by a `CircleDeg1Map`. -/
noncomputable def toCircle (F : CircleDeg1Map) : UnitAddCircle → UnitAddCircle :=
  F.periodic_coe_toCircle.lift

lemma toCircle_def (F : CircleDeg1Map) : F.toCircle = F.periodic_coe_toCircle.lift := by rfl

@[simp, grind =] lemma toCircle_coe (F : CircleDeg1Map) (x : ℝ) :
    F.toCircle (x : UnitAddCircle) = (F x : UnitAddCircle) := by rfl

/-- Continuity of `F.toCircle` on `UnitAddCircle`. -/
theorem continuous_toCircle (F : CircleDeg1Map) : Continuous F.toCircle :=
  AddCircle.continuous_of_lift F.continuous fun _ ↦ rfl

@[simp, grind =] lemma toCircle_iterate_coe (F : CircleDeg1Map) (n : ℕ) (x : ℝ) :
    F.toCircle^[n] (x : UnitAddCircle) = ((F^[n] x : ℝ) : UnitAddCircle) := by
  induction n with | zero => rfl | succ k ih => simp [iterate_succ_apply', ih]

@[simp, grind =] lemma toCircle_translate (α : ℝ) : (translate α).toCircle = circleRotation α := by
  ext z; induction z using QuotientAddGroup.induction_on; rfl

/-- Every `CircleDeg1Map` is a degree-one continuous lift of `F.toCircle`. -/
theorem isCircleDeg1MapLift (F : CircleDeg1Map) : IsCircleDeg1MapLift F F.toCircle :=
  ⟨⟨F.continuous, fun _ ↦ rfl⟩, F.map_add_one⟩

/-- Promote a monotone `CircleDeg1Map` to `CircleDeg1Lift`. -/
def toCircleDeg1Lift (F : CircleDeg1Map) (hmono : Monotone F) : CircleDeg1Lift :=
  ⟨⟨F, hmono⟩, F.map_add_one⟩

@[simp, grind =] lemma coe_toCircleDeg1Lift (F : CircleDeg1Map) (hmono : Monotone F) :
    ⇑(F.toCircleDeg1Lift hmono) = F := by rfl

/-- Pointwise displacement difference lies in the `[0, 1]`-image for the sup metric. -/
theorem abs_sub_mem_Icc_image (F G : CircleDeg1Map) (x : ℝ) :
    |F x - G x| ∈ (fun t : ℝ ↦ |F t - G t|) '' Set.Icc 0 1 := by
  refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
  dsimp only; rw [Int.fract, F.map_sub_int, G.map_sub_int]; ring_nf

/-- Uniform sup-norm metric space structure on `CircleDeg1Map`. -/
noncomputable instance instMetricSpace : MetricSpace CircleDeg1Map where
  dist F G := sSup ((fun x : ℝ ↦ |F x - G x|) '' Set.Icc 0 1)
  dist_self F := by
    have hset : (fun x : ℝ ↦ |F x - F x|) '' Set.Icc 0 1 = {0} := by
      ext y; simp only [sub_self, abs_zero, mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩⟩
    rw [hset, csSup_singleton]
  dist_comm F G := by congr 1; ext y; simp only [mem_image, abs_sub_comm]
  dist_triangle F G H := csSup_le ⟨|F 0 - H 0|, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
    fun _ ⟨x, _, h⟩ ↦ h ▸ (abs_sub_le (F x) (G x) (H x)).trans (add_le_add
      (le_csSup (isCompact_Icc.image (F.continuous.sub G.continuous).abs).bddAbove
        (abs_sub_mem_Icc_image F G x))
      (le_csSup (isCompact_Icc.image (G.continuous.sub H.continuous).abs).bddAbove
        (abs_sub_mem_Icc_image G H x)))
  eq_of_dist_eq_zero {F G} h := ext fun x ↦ by
    have hle := le_csSup (isCompact_Icc.image (F.continuous.sub G.continuous).abs).bddAbove
      (abs_sub_mem_Icc_image F G x)
    change sSup ((fun t : ℝ ↦ |F t - G t|) '' Set.Icc 0 1) = 0 at h
    dsimp only [Pi.sub_apply] at hle; rw [h] at hle; exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

lemma dist_def (F G : CircleDeg1Map) :
    dist F G = sSup ((fun x : ℝ ↦ |F x - G x|) '' Set.Icc 0 1) := by rfl

/-- Pointwise bound $|F(x) - G(x)| \le d_\infty(F, G)$. -/
theorem abs_sub_le_dist (F G : CircleDeg1Map) (x : ℝ) : |F x - G x| ≤ dist F G :=
  le_csSup (isCompact_Icc.image (F.continuous.sub G.continuous).abs).bddAbove
    (abs_sub_mem_Icc_image F G x)

/-- Characterization of $d_\infty(F, G) \le C$ as a uniform pointwise bound on $\mathbb{R}$. -/
theorem dist_le_iff {F G : CircleDeg1Map} {C : ℝ} : dist F G ≤ C ↔ ∀ x : ℝ, |F x - G x| ≤ C :=
  ⟨fun h x ↦ (abs_sub_le_dist F G x).trans h, fun h ↦ csSup_le
    ⟨|F 0 - G 0|, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ (by rintro _ ⟨x, -, rfl⟩; exact h x)⟩

/-- Characterization of $d_\infty(F, G) < C$ as a uniform strict bound on $\mathbb{R}$. -/
theorem dist_lt_iff {F G : CircleDeg1Map} {C : ℝ} : dist F G < C ↔ ∀ x : ℝ, |F x - G x| < C :=
  ⟨fun h x ↦ (abs_sub_le_dist F G x).trans_lt h, fun h ↦ by
    obtain ⟨x, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      (F.continuous.sub G.continuous).abs.continuousOn
    exact (le_antisymm (abs_sub_le_dist F G x) (csSup_le
      ⟨|F 0 - G 0|, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))) ▸ h x⟩

@[simp, grind =] theorem dist_translate (α β : ℝ) : dist (translate α) (translate β) = |α - β| :=
  le_antisymm (dist_le_iff.mpr fun _ ↦ by simp)
    (by simpa using abs_sub_le_dist (translate α) (translate β) 0)

/-- Induced circle maps satisfy $d_{\mathbb{S}}(\bar{F}(z), \bar{G}(z)) \le d_\infty(F, G)$. -/
theorem dist_toCircle_le_dist (F G : CircleDeg1Map) (z : UnitAddCircle) :
    dist (F.toCircle z) (G.toCircle z) ≤ dist F G := by
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [F.toCircle_coe, G.toCircle_coe]
  exact (UnitAddCircle.dist_coe_le_abs_add_int_sub (F x) (G x) 0).trans
    (by simpa using abs_sub_le_dist F G x)

/-- Nontriviality of `CircleDeg1Map`. -/
instance instNontrivial : Nontrivial CircleDeg1Map := ⟨⟨translate 0, translate 1, fun h ↦ by
  have h0 := DFunLike.congr_fun h 0; simp only [translate_apply, add_zero] at h0; linarith⟩⟩

end CircleDeg1Map

/-- Promote a continuous `CircleDeg1Lift` to `PaperLib.Dynamics.CircleDeg1Map`. -/
def CircleDeg1Lift.toCircleDeg1Map (F : CircleDeg1Lift) (hcont : Continuous F) :
    CircleDeg1Map := ⟨F, hcont, F.map_add_one⟩

@[simp, grind =] lemma CircleDeg1Lift.coe_toCircleDeg1Map (F : CircleDeg1Lift)
    (hcont : Continuous F) : ⇑(CircleDeg1Lift.toCircleDeg1Map F hcont) = F := by rfl

end CircleDeg1Map

section RotationNumbersAndSets

/-- Upper pointwise rotation number $\overline{\rho}(F, x) = \limsup_{n \to \infty}
(F^n(x) - x)/n$. -/
noncomputable def upperRotNum (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop

lemma upperRotNum_def (F : ℝ → ℝ) (x : ℝ) :
    upperRotNum F x = Filter.limsup (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop := by rfl

/-- Lower pointwise rotation number $\underline{\rho}(F, x) = \liminf_{n \to \infty}
(F^n(x) - x)/n$. -/
noncomputable def lowerRotNum (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop

lemma lowerRotNum_def (F : ℝ → ℝ) (x : ℝ) :
    lowerRotNum F x = Filter.liminf (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop := by rfl

/-- Existence of the pointwise rotation number $\rho(F, x)$ in $\mathbb{R}$. -/
def HasRotNum (F : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ ρ : ℝ, Filter.Tendsto (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop (𝓝 ρ)

lemma hasRotNum_def (F : ℝ → ℝ) (x : ℝ) : HasRotNum F x =
    (∃ ρ : ℝ, Filter.Tendsto (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop (𝓝 ρ)) := by rfl

@[grind =] lemma hasRotNum_iff (F : ℝ → ℝ) (x : ℝ) : HasRotNum F x ↔
    ∃ ρ : ℝ, Filter.Tendsto (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop (𝓝 ρ) := Iff.rfl

/-- Pointwise rotation number $\rho(F, x) = \lim_{n \to \infty} (F^n(x) - x)/n$. -/
noncomputable def rotNum (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ))

lemma rotNum_def (F : ℝ → ℝ) (x : ℝ) :
    rotNum F x = Filter.limUnder Filter.atTop (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) := by rfl

/-- Convergence of displacement ratios to `rotNum F x` under `HasRotNum F x`. -/
theorem HasRotNum.tendsto_rotNum {F : ℝ → ℝ} {x : ℝ} (h : HasRotNum F x) :
    Filter.Tendsto (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop (𝓝 (rotNum F x)) := by
  obtain ⟨ρ, hρ⟩ := h; rwa [rotNum_def, hρ.limUnder_eq]

/-- Deriving `HasRotNum` and `rotNum` from convergence of displacement ratios. -/
theorem hasRotNum_of_tendsto {F : ℝ → ℝ} {x ρ : ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop (𝓝 ρ)) :
    HasRotNum F x ∧ rotNum F x = ρ := ⟨⟨ρ, h⟩, h.limUnder_eq⟩

/-- Upper rotation set $\{\overline{\rho}(F, x) \mid x \in \mathbb{R}\}$. -/
noncomputable def upperRotSet (F : ℝ → ℝ) : Set ℝ := Set.range (upperRotNum F)

lemma upperRotSet_def (F : ℝ → ℝ) : upperRotSet F = Set.range (upperRotNum F) := by rfl

@[grind =] lemma mem_upperRotSet_iff (F : ℝ → ℝ) (ρ : ℝ) :
    ρ ∈ upperRotSet F ↔ ∃ x : ℝ, upperRotNum F x = ρ := Iff.rfl

/-- Lower rotation set $\{\underline{\rho}(F, x) \mid x \in \mathbb{R}\}$. -/
noncomputable def lowerRotSet (F : ℝ → ℝ) : Set ℝ := Set.range (lowerRotNum F)

lemma lowerRotSet_def (F : ℝ → ℝ) : lowerRotSet F = Set.range (lowerRotNum F) := by rfl

@[grind =] lemma mem_lowerRotSet_iff (F : ℝ → ℝ) (ρ : ℝ) :
    ρ ∈ lowerRotSet F ↔ ∃ x : ℝ, lowerRotNum F x = ρ := Iff.rfl

/-- Pointwise rotation set $\{\rho(F, x) \mid x \in \mathbb{R},\ \mathrm{HasRotNum}(F, x)\}$. -/
def rotSet (F : ℝ → ℝ) : Set ℝ := {ρ : ℝ | ∃ x : ℝ, HasRotNum F x ∧ rotNum F x = ρ}

lemma rotSet_def (F : ℝ → ℝ) :
    rotSet F = {ρ : ℝ | ∃ x : ℝ, HasRotNum F x ∧ rotNum F x = ρ} := by rfl

@[grind =] lemma mem_rotSet_iff (F : ℝ → ℝ) (ρ : ℝ) :
    ρ ∈ rotSet F ↔ ∃ x : ℝ, HasRotNum F x ∧ rotNum F x = ρ := Iff.rfl

namespace CircleDeg1Map

/-- Uniform displacement bound $|F^n(x) - x| \le n \cdot d_\infty(F, \mathrm{id})$. -/
theorem abs_iterate_sub_le (F : CircleDeg1Map) (n : ℕ) (x : ℝ) :
    |F^[n] x - x| ≤ (n : ℝ) * dist F 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : |F (F^[k] x) - F^[k] x| ≤ dist F 1 := by
      simpa [coe_one, id] using F.abs_sub_le_dist 1 (F^[k] x)
    rw [iterate_succ_apply', Nat.cast_add_one, add_mul, one_mul]
    exact (abs_sub_le (F (F^[k] x)) (F^[k] x) x).trans
      ((add_le_add hstep ih).trans_eq (add_comm _ _))

/-- Uniform boundedness of displacement ratios $|(F^n(x) - x)/n| \le d_\infty(F, \mathrm{id})$. -/
theorem abs_iterate_sub_div_le (F : CircleDeg1Map) (n : ℕ) (x : ℝ) :
    |(F^[n] x - x) / (n : ℝ)| ≤ dist F 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dist_nonneg]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, mul_comm]; exact F.abs_iterate_sub_le n x

/-- Upper boundedness of displacement ratios along `atTop`. -/
theorem isBoundedUnder_le_iterate_sub_div (F : CircleDeg1Map) (x : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) :=
  ⟨dist F 1, Filter.eventually_atTop.mpr
    ⟨0, fun n _ ↦ (abs_le.mp (F.abs_iterate_sub_div_le n x)).2⟩⟩

/-- Lower boundedness of displacement ratios along `atTop`. -/
theorem isBoundedUnder_ge_iterate_sub_div (F : CircleDeg1Map) (x : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) :=
  ⟨-dist F 1, Filter.eventually_atTop.mpr
    ⟨0, fun n _ ↦ (abs_le.mp (F.abs_iterate_sub_div_le n x)).1⟩⟩

/-- For $F \in \mathcal{L}_1$, `HasRotNum F x` holds iff `upperRotNum F x = lowerRotNum F x`. -/
theorem hasRotNum_iff_upperRotNum_eq_lowerRotNum (F : CircleDeg1Map) (x : ℝ) :
    HasRotNum F x ↔ upperRotNum F x = lowerRotNum F x :=
  ⟨fun h ↦ h.tendsto_rotNum.limsup_eq.trans h.tendsto_rotNum.liminf_eq.symm,
    fun h ↦ ⟨upperRotNum F x, tendsto_of_liminf_eq_limsup h.symm rfl
      (F.isBoundedUnder_le_iterate_sub_div x) (F.isBoundedUnder_ge_iterate_sub_div x)⟩⟩

end CircleDeg1Map

theorem CircleDeg1Lift.hasRotNum (F : CircleDeg1Lift) (x : ℝ) : HasRotNum F x :=
  ⟨F.translationNumber, by simpa [F.coe_pow] using F.tendsto_translationNumber x⟩

@[simp, grind =] theorem CircleDeg1Lift.rotNum_eq_translationNumber
    (F : CircleDeg1Lift) (x : ℝ) : rotNum F x = F.translationNumber :=
  (hasRotNum_of_tendsto (by simpa [F.coe_pow] using F.tendsto_translationNumber x)).2

@[simp, grind =] theorem CircleDeg1Lift.upperRotNum_eq_translationNumber
    (F : CircleDeg1Lift) (x : ℝ) : upperRotNum F x = F.translationNumber :=
  (CircleDeg1Lift.hasRotNum F x).tendsto_rotNum.limsup_eq.trans
    (CircleDeg1Lift.rotNum_eq_translationNumber F x)

@[simp, grind =] theorem CircleDeg1Lift.lowerRotNum_eq_translationNumber
    (F : CircleDeg1Lift) (x : ℝ) : lowerRotNum F x = F.translationNumber :=
  (CircleDeg1Lift.hasRotNum F x).tendsto_rotNum.liminf_eq.trans
    (CircleDeg1Lift.rotNum_eq_translationNumber F x)

@[simp, grind =] theorem CircleDeg1Lift.rotSet_eq_singleton (F : CircleDeg1Lift) :
    rotSet F = {F.translationNumber} := by
  ext ρ; refine ⟨fun ⟨x, _, h⟩ ↦ by simpa using h.symm, fun h ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp h]; exact ⟨0, CircleDeg1Lift.hasRotNum F 0, by simp⟩

end RotationNumbersAndSets

section MonotoneEnvelopesAndWaterLevel

namespace CircleDeg1Map

private lemma bddBelow_image_Ici (F : CircleDeg1Map) (x : ℝ) : BddBelow (F '' Set.Ici x) :=
  ⟨x - dist F 1, fun _ ⟨y, hy, h⟩ ↦ h ▸ by
    have hb : |F y - y| ≤ dist F 1 := by simpa [coe_one, id] using F.abs_sub_le_dist 1 y
    linarith [(abs_le.mp hb).1, mem_Ici.mp hy]⟩

private lemma bddAbove_image_Iic (F : CircleDeg1Map) (x : ℝ) : BddAbove (F '' Set.Iic x) :=
  ⟨x + dist F 1, fun _ ⟨y, hy, h⟩ ↦ h ▸ by
    have hb : |F y - y| ≤ dist F 1 := by simpa [coe_one, id] using F.abs_sub_le_dist 1 y
    linarith [(abs_le.mp hb).2, mem_Iic.mp hy]⟩

private lemma exists_mem_Icc_eq_sInf_Ici (F : CircleDeg1Map) (x : ℝ) :
    ∃ y ∈ Set.Icc x (x + 1), F y = sInf (F '' Set.Ici x) := by
  have hsub : Set.Icc x (x + 1) ⊆ Set.Ici x := fun _ hy ↦ hy.1
  have hsInf : sInf (F '' Set.Ici x) = sInf (F '' Set.Icc x (x + 1)) := by
    refine le_antisymm (csInf_le_csInf (bddBelow_image_Ici F x)
      ⟨F x, x, ⟨le_rfl, by linarith⟩, rfl⟩ (image_mono hsub))
      (le_csInf ⟨F x, x, self_mem_Ici, rfl⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩; set k : ℤ := ⌊y - x⌋
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (sub_nonneg.mpr hy)
    have hFy : F (y - (k : ℝ)) ≤ F y := by have h := F.map_sub_int y k; linarith
    exact (csInf_le ((bddBelow_image_Ici F x).mono (image_mono hsub)) ⟨y - k,
      ⟨by linarith [Int.floor_le (y - x)],
        by linarith [Int.lt_floor_add_one (y - x)]⟩, rfl⟩).trans hFy
  obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : x ≤ x + 1)) F.continuous.continuousOn
  refine ⟨y, hy, le_antisymm ?_ (csInf_le (bddBelow_image_Ici F x) ⟨y, hy.1, rfl⟩)⟩
  rw [hsInf]
  exact le_csInf ⟨F x, x, ⟨le_rfl, by linarith⟩, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hymin hz)

private lemma monotone_sInf_Ici (F : CircleDeg1Map) :
    Monotone (fun x : ℝ ↦ sInf (F '' Set.Ici x)) := fun _ _ hxy ↦
  csInf_le_csInf (bddBelow_image_Ici F _) ⟨_, _, self_mem_Ici, rfl⟩
    (image_mono (Ici_subset_Ici.mpr hxy))

/-- Lower monotone envelope $F_\ell(x) = \inf \{F(y) \mid y \ge x\}$ of $F \in \mathcal{L}_1$. -/
noncomputable def lowerBoundMap (F : CircleDeg1Map) : CircleDeg1Map where
  toFun x := sInf (F '' Set.Ici x)
  continuous' := by
    rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 2)).uniformContinuousOn_of_continuous
        F.continuous.continuousOn) ε hε
    have hstep : ∀ u v : ℝ, u ∈ Set.Icc (x₀ - 1) x₀ → v ∈ Set.Icc x₀ (x₀ + 1) →
        v - u < min δ 1 → sInf (F '' Set.Ici v) < sInf (F '' Set.Ici u) + ε :=
      fun u v hu hv hvu ↦ by
      obtain ⟨y, hy, hFy⟩ := exists_mem_Icc_eq_sInf_Ici F u
      rcases le_total v y with hvy | hyv
      · exact (csInf_le (bddBelow_image_Ici F v) ⟨y, hvy, rfl⟩).trans_lt (by linarith)
      · have hF : |F v - F y| < ε := by
          simpa [Real.dist_eq] using hδ v ⟨by linarith [hv.1], by linarith [hv.2]⟩
            y ⟨by linarith [hu.1, hy.1], by linarith [hu.2, hy.2]⟩
            (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyv)]
                linarith [hy.1, lt_of_lt_of_le hvu (min_le_left _ _)])
        have := csInf_le (bddBelow_image_Ici F v) ⟨v, self_mem_Ici, rfl⟩
        linarith [(abs_lt.mp hF).2]
    refine ⟨min δ 1, lt_min hδpos zero_lt_one, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hlt1 : |x - x₀| < 1 := lt_of_lt_of_le hx (min_le_right _ _)
    rcases le_total x₀ x with hle | hle
    · have hmono := monotone_sInf_Ici F hle
      have hup := hstep x₀ x ⟨by linarith, le_rfl⟩ ⟨hle, by linarith [(abs_lt.mp hlt1).2]⟩
        (by linarith [(abs_lt.mp hx).2])
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have hmono := monotone_sInf_Ici F hle
      have hup := hstep x x₀ ⟨by linarith [(abs_lt.mp hlt1).1], hle⟩ ⟨le_rfl, by linarith⟩
        (by linarith [(abs_lt.mp hx).1])
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  map_add_one' x := by
    refine le_antisymm ?_ (le_csInf ⟨F (x + 1), x + 1, self_mem_Ici, rfl⟩ ?_)
    · have hle : sInf (F '' Set.Ici (x + 1)) - 1 ≤ sInf (F '' Set.Ici x) :=
        le_csInf ⟨F x, x, self_mem_Ici, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ by
          have := csInf_le (bddBelow_image_Ici F (x + 1)) ⟨y + 1, by simpa using hy, rfl⟩
          rw [F.map_add_one] at this; linarith
      linarith
    · rintro _ ⟨y, hy, rfl⟩
      have h1 : F (y - 1) = F y - 1 := by simpa using F.map_sub_int y 1
      have hle := csInf_le (bddBelow_image_Ici F x)
        ⟨y - 1, mem_Ici.mpr (by linarith [mem_Ici.mp hy]), rfl⟩
      linarith

@[simp, grind =] lemma lowerBoundMap_apply (F : CircleDeg1Map) (x : ℝ) :
    lowerBoundMap F x = sInf (F '' Set.Ici x) := by rfl

theorem continuous_lowerBoundMap (F : CircleDeg1Map) : Continuous (lowerBoundMap F) :=
  (lowerBoundMap F).continuous

theorem monotone_lowerBoundMap (F : CircleDeg1Map) : Monotone (lowerBoundMap F) :=
  monotone_sInf_Ici F

theorem lowerBoundMap_add_one (F : CircleDeg1Map) (x : ℝ) :
    lowerBoundMap F (x + 1) = lowerBoundMap F x + 1 := (lowerBoundMap F).map_add_one x

theorem lowerBoundMap_le (F : CircleDeg1Map) {x y : ℝ} (hxy : x ≤ y) :
    lowerBoundMap F x ≤ F y := csInf_le (bddBelow_image_Ici F x) ⟨y, hxy, rfl⟩

theorem lowerBoundMap_le_coe (F : CircleDeg1Map) : lowerBoundMap F ≤ F := fun _ ↦
  F.lowerBoundMap_le le_rfl

theorem le_lowerBoundMap_iff (F : CircleDeg1Map) {x a : ℝ} :
    a ≤ lowerBoundMap F x ↔ ∀ y ≥ x, a ≤ F y :=
  ⟨fun h y hy ↦ h.trans (F.lowerBoundMap_le hy),
    fun h ↦ le_csInf ⟨_, _, self_mem_Ici, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)⟩

theorem exists_mem_Icc_eq_lowerBoundMap (F : CircleDeg1Map) (x : ℝ) :
    ∃ y ∈ Set.Icc x (x + 1), F y = lowerBoundMap F x := exists_mem_Icc_eq_sInf_Ici F x

private lemma sSup_image_Iic_eq_neg_lowerBoundMap_negLift (F : CircleDeg1Map) (x : ℝ) :
    sSup (F '' Set.Iic x) = -lowerBoundMap F.negLift (-x) := by
  rw [lowerBoundMap_apply]
  refine le_antisymm (csSup_le ⟨_, _, self_mem_Iic, rfl⟩ ?_)
    (neg_le.mp (le_csInf ⟨_, _, self_mem_Ici, rfl⟩ ?_))
  · rintro _ ⟨y, hy, rfl⟩
    have h := csInf_le (bddBelow_image_Ici F.negLift (-x))
      ⟨-y, mem_Ici.mpr (by linarith [mem_Iic.mp hy]), rfl⟩
    rw [negLift_apply, neg_neg] at h; linarith
  · rintro _ ⟨y, hy, rfl⟩
    have h := le_csSup (bddAbove_image_Iic F x) ⟨-y, mem_Iic.mpr (by linarith [mem_Ici.mp hy]), rfl⟩
    simp only [negLift_apply]; linarith

/-- Upper monotone envelope $F_u(x) = \sup \{F(y) \mid y \le x\}$ of $F \in \mathcal{L}_1$. -/
noncomputable def upperBoundMap (F : CircleDeg1Map) : CircleDeg1Map where
  toFun x := sSup (F '' Set.Iic x)
  continuous' := by
    have heq : (fun x : ℝ ↦ sSup (F '' Set.Iic x)) = fun x : ℝ ↦ -lowerBoundMap F.negLift (-x) :=
      funext (sSup_image_Iic_eq_neg_lowerBoundMap_negLift F)
    rw [heq]; exact ((continuous_lowerBoundMap F.negLift).comp continuous_neg).neg
  map_add_one' x := by
    simp only [sSup_image_Iic_eq_neg_lowerBoundMap_negLift]
    have h := (lowerBoundMap F.negLift).map_add_one (-x - 1)
    rw [show -x - 1 + 1 = -x by ring] at h; rw [show -(x + 1) = -x - 1 by ring]; linarith

@[simp, grind =] lemma upperBoundMap_apply (F : CircleDeg1Map) (x : ℝ) :
    upperBoundMap F x = sSup (F '' Set.Iic x) := by rfl

theorem continuous_upperBoundMap (F : CircleDeg1Map) : Continuous (upperBoundMap F) :=
  (upperBoundMap F).continuous

theorem monotone_upperBoundMap (F : CircleDeg1Map) : Monotone (upperBoundMap F) := fun _ _ hxy ↦
  csSup_le_csSup (bddAbove_image_Iic F _) ⟨_, _, self_mem_Iic, rfl⟩
    (image_mono (Iic_subset_Iic.mpr hxy))

theorem upperBoundMap_add_one (F : CircleDeg1Map) (x : ℝ) :
    upperBoundMap F (x + 1) = upperBoundMap F x + 1 := (upperBoundMap F).map_add_one x

theorem le_upperBoundMap (F : CircleDeg1Map) {x y : ℝ} (hyx : y ≤ x) :
    F y ≤ upperBoundMap F x := le_csSup (bddAbove_image_Iic F x) ⟨y, hyx, rfl⟩

theorem coe_le_upperBoundMap (F : CircleDeg1Map) : F ≤ upperBoundMap F := fun _ ↦
  F.le_upperBoundMap le_rfl

theorem upperBoundMap_le_iff (F : CircleDeg1Map) {x a : ℝ} :
    upperBoundMap F x ≤ a ↔ ∀ y ≤ x, F y ≤ a :=
  ⟨fun h y hy ↦ (F.le_upperBoundMap hy).trans h,
    fun h ↦ csSup_le ⟨_, _, self_mem_Iic, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)⟩

theorem lowerBoundMap_eq_self_of_monotone {F : CircleDeg1Map} (hmono : Monotone F) :
    lowerBoundMap F = F := ext fun _ ↦
  le_antisymm (F.lowerBoundMap_le le_rfl) ((F.le_lowerBoundMap_iff).mpr fun _ hy ↦ hmono hy)

theorem upperBoundMap_eq_self_of_monotone {F : CircleDeg1Map} (hmono : Monotone F) :
    upperBoundMap F = F := ext fun _ ↦
  le_antisymm ((F.upperBoundMap_le_iff).mpr fun _ hy ↦ hmono hy) (F.le_upperBoundMap le_rfl)

/-- Both monotone envelopes are $1$-Lipschitz in $d_\infty$. -/
theorem dist_lowerBoundMap_le (F G : CircleDeg1Map) :
    dist (lowerBoundMap F) (lowerBoundMap G) ≤ dist F G := dist_le_iff.mpr fun x ↦ abs_le.mpr
  ⟨by have h : G.lowerBoundMap x - dist F G ≤ F.lowerBoundMap x := (le_lowerBoundMap_iff _).mpr
        fun y hy ↦ by linarith [(abs_le.mp (F.abs_sub_le_dist G y)).1, G.lowerBoundMap_le hy]
      linarith,
   by have h : F.lowerBoundMap x - dist F G ≤ G.lowerBoundMap x := (le_lowerBoundMap_iff _).mpr
        fun y hy ↦ by linarith [(abs_le.mp (F.abs_sub_le_dist G y)).2, F.lowerBoundMap_le hy]
      linarith⟩

theorem dist_upperBoundMap_le (F G : CircleDeg1Map) :
    dist (upperBoundMap F) (upperBoundMap G) ≤ dist F G := dist_le_iff.mpr fun x ↦ abs_le.mpr
  ⟨by have h : G.upperBoundMap x ≤ F.upperBoundMap x + dist F G := (upperBoundMap_le_iff _).mpr
        fun y hy ↦ by linarith [(abs_le.mp (F.abs_sub_le_dist G y)).1, F.le_upperBoundMap hy]
      linarith,
   by have h : F.upperBoundMap x ≤ G.upperBoundMap x + dist F G := (upperBoundMap_le_iff _).mpr
        fun y hy ↦ by linarith [(abs_le.mp (F.abs_sub_le_dist G y)).2, G.le_upperBoundMap hy]
      linarith⟩

/-- Canonical `CircleDeg1Lift` coercion of $F_\ell$. -/
noncomputable def lowerBoundLift (F : CircleDeg1Map) : CircleDeg1Lift :=
  (lowerBoundMap F).toCircleDeg1Lift (monotone_lowerBoundMap F)

@[simp, grind =] lemma coe_lowerBoundLift (F : CircleDeg1Map) :
    ⇑F.lowerBoundLift = lowerBoundMap F := by rfl

/-- Canonical `CircleDeg1Lift` coercion of $F_u$. -/
noncomputable def upperBoundLift (F : CircleDeg1Map) : CircleDeg1Lift :=
  (upperBoundMap F).toCircleDeg1Lift (monotone_upperBoundMap F)

@[simp, grind =] lemma coe_upperBoundLift (F : CircleDeg1Map) :
    ⇑F.upperBoundLift = upperBoundMap F := by rfl

private lemma iterate_le_of_mono {L U : ℝ → ℝ} (hLU : ∀ y, L y ≤ U y)
    (hmono : Monotone L ∨ Monotone U) (n : ℕ) (x : ℝ) : L^[n] x ≤ U^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    rcases hmono with hL | hU <;> [exact (hL ih).trans (hLU _); exact (hLU _).trans (hU ih)]

/-- $\tau(F_\ell) \le \underline{\rho}(F, x)$ for $F \in \mathcal{L}_1$. -/
theorem lowerBoundLift_translationNumber_le_lowerRotNum (F : CircleDeg1Map) (x : ℝ) :
    F.lowerBoundLift.translationNumber ≤ lowerRotNum F x := by
  rw [← CircleDeg1Lift.lowerRotNum_eq_translationNumber F.lowerBoundLift x,
    lowerRotNum_def, lowerRotNum_def]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
    ((lowerBoundMap F).isBoundedUnder_ge_iterate_sub_div x)
    ((F.isBoundedUnder_le_iterate_sub_div x).isCoboundedUnder_ge)
  have hiter : (⇑F.lowerBoundLift)^[n] x ≤ F^[n] x := by
    simpa [coe_lowerBoundLift] using
      iterate_le_of_mono F.lowerBoundMap_le_coe (Or.inl (monotone_lowerBoundMap F)) n x
  gcongr

/-- $\overline{\rho}(F, x) \le \tau(F_u)$ for $F \in \mathcal{L}_1$. -/
theorem upperRotNum_le_upperBoundLift_translationNumber (F : CircleDeg1Map) (x : ℝ) :
    upperRotNum F x ≤ F.upperBoundLift.translationNumber := by
  rw [← CircleDeg1Lift.upperRotNum_eq_translationNumber F.upperBoundLift x,
    upperRotNum_def, upperRotNum_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
    ((F.isBoundedUnder_ge_iterate_sub_div x).isCoboundedUnder_le)
    ((upperBoundMap F).isBoundedUnder_le_iterate_sub_div x)
  have hiter : F^[n] x ≤ (⇑F.upperBoundLift)^[n] x := by
    simpa [coe_upperBoundLift] using
      iterate_le_of_mono F.coe_le_upperBoundMap (Or.inr (monotone_upperBoundMap F)) n x
  gcongr

/-- Water-level map $F_\mu = (\min(F, F_\ell + \mu))_u$ for $F \in \mathcal{L}_1$. -/
noncomputable def waterLevelMap (F : CircleDeg1Map) (μ : ℝ) : CircleDeg1Map :=
  upperBoundMap (F ⊓ (lowerBoundMap F).addConst μ)

lemma waterLevelMap_def (F : CircleDeg1Map) (μ : ℝ) :
    waterLevelMap F μ = upperBoundMap (F ⊓ (lowerBoundMap F).addConst μ) := by rfl

@[simp, grind =] lemma waterLevelMap_apply (F : CircleDeg1Map) (μ x : ℝ) : waterLevelMap F μ x =
    sSup ((fun y : ℝ ↦ min (F y) (lowerBoundMap F y + μ)) '' Set.Iic x) := by rfl

theorem monotone_waterLevelMap (F : CircleDeg1Map) (μ : ℝ) : Monotone (waterLevelMap F μ) :=
  monotone_upperBoundMap _

/-- Canonical `CircleDeg1Lift` coercion of the water-level map $F_\mu$. -/
noncomputable def waterLevelLift (F : CircleDeg1Map) (μ : ℝ) : CircleDeg1Lift :=
  (waterLevelMap F μ).toCircleDeg1Lift (monotone_waterLevelMap F μ)

@[simp, grind =] lemma coe_waterLevelLift (F : CircleDeg1Map) (μ : ℝ) :
    ⇑(F.waterLevelLift μ) = waterLevelMap F μ := by rfl

theorem waterLevelMap_mono_param (F : CircleDeg1Map) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    waterLevelMap F μ₁ ≤ waterLevelMap F μ₂ := fun x ↦ by
  simp only [waterLevelMap_apply]
  refine csSup_le ⟨_, x, self_mem_Iic, rfl⟩ ?_; rintro _ ⟨y, hy, rfl⟩
  exact (min_le_min le_rfl (add_le_add_right hμ _)).trans (le_csSup
    (bddAbove_image_Iic (F ⊓ (lowerBoundMap F).addConst μ₂) x) ⟨y, hy, rfl⟩)

theorem lowerBoundMap_le_waterLevelMap (F : CircleDeg1Map) {μ : ℝ} (hμ : 0 ≤ μ) :
    lowerBoundMap F ≤ waterLevelMap F μ := fun x ↦
  (le_min (F.lowerBoundMap_le_coe x) (by simp [hμ])).trans
    ((F ⊓ (lowerBoundMap F).addConst μ).coe_le_upperBoundMap x)

theorem waterLevelMap_le_upperBoundMap (F : CircleDeg1Map) (μ : ℝ) :
    waterLevelMap F μ ≤ upperBoundMap F := fun x ↦ by
  simp only [waterLevelMap_apply, upperBoundMap_apply]
  refine csSup_le ⟨_, x, self_mem_Iic, rfl⟩ ?_; rintro _ ⟨y, hy, rfl⟩
  exact (min_le_left _ _).trans (le_csSup (bddAbove_image_Iic F x) ⟨y, hy, rfl⟩)

theorem waterLevelMap_eq_lowerBoundMap_addConst_of_nonpos (F : CircleDeg1Map) {μ : ℝ}
    (hμ : μ ≤ 0) : waterLevelMap F μ = (lowerBoundMap F).addConst μ := by
  have heq : F ⊓ (lowerBoundMap F).addConst μ = (lowerBoundMap F).addConst μ := by
    ext x; simp only [inf_apply, addConst_apply, min_eq_right_iff]
    linarith [F.lowerBoundMap_le_coe x]
  rw [waterLevelMap_def, heq, upperBoundMap_eq_self_of_monotone]
  intro _ _ hxy; simp only [addConst_apply]; linarith [monotone_lowerBoundMap F hxy]

theorem waterLevelMap_eq_upperBoundMap_of_dist_le (F : CircleDeg1Map) {μ : ℝ}
    (hμ : dist F (lowerBoundMap F) ≤ μ) : waterLevelMap F μ = upperBoundMap F := by
  have heq : F ⊓ (lowerBoundMap F).addConst μ = F := by
    ext x; simp only [inf_apply, addConst_apply, min_eq_left_iff]
    linarith [(abs_le.mp (F.abs_sub_le_dist (lowerBoundMap F) x)).2]
  rw [waterLevelMap_def, heq]

theorem dist_waterLevelMap_le (F : CircleDeg1Map) (μ₁ μ₂ : ℝ) :
    dist (waterLevelMap F μ₁) (waterLevelMap F μ₂) ≤ |μ₁ - μ₂| := by
  refine (dist_upperBoundMap_le _ _).trans (dist_le_iff.mpr fun x ↦ ?_)
  simp only [inf_apply, addConst_apply]
  have hbound : -|μ₁ - μ₂| ≤ μ₁ - μ₂ ∧ μ₁ - μ₂ ≤ |μ₁ - μ₂| := abs_le.mp le_rfl
  rw [abs_le]; constructor <;> rcases min_cases (F x) (lowerBoundMap F x + μ₁) with h1 | h1 <;>
    rcases min_cases (F x) (lowerBoundMap F x + μ₂) with h2 | h2 <;> linarith

end CircleDeg1Map

/-- Open constancy locus $C(G) \subseteq \mathbb{R}$. -/
def constancyLocus (G : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ a b : ℝ, x ∈ Set.Ioo a b ∧ ∀ y ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, G y = G z}

lemma constancyLocus_def (G : ℝ → ℝ) : constancyLocus G =
    {x : ℝ | ∃ a b : ℝ, x ∈ Set.Ioo a b ∧ ∀ y ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, G y = G z} := by rfl

@[grind =] lemma mem_constancyLocus_iff (G : ℝ → ℝ) (x : ℝ) : x ∈ constancyLocus G ↔
    ∃ a b : ℝ, x ∈ Set.Ioo a b ∧ ∀ y ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, G y = G z := Iff.rfl

/-- Union-of-open-intervals characterization of `constancyLocus G`. -/
theorem constancyLocus_eq_iUnion_Ioo (G : ℝ → ℝ) : constancyLocus G =
    ⋃ (a : ℝ) (b : ℝ) (_ : ∀ y ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, G y = G z), Set.Ioo a b := by
  ext x; simp only [mem_constancyLocus_iff, mem_iUnion]
  exact ⟨fun ⟨a, b, hx, hc⟩ ↦ ⟨a, b, hc, hx⟩, fun ⟨a, b, hc, hx⟩ ↦ ⟨a, b, hx, hc⟩⟩

/-- Openness of `constancyLocus G` in $\mathbb{R}$. -/
theorem isOpen_constancyLocus (G : ℝ → ℝ) : IsOpen (constancyLocus G) := by
  rw [constancyLocus_eq_iUnion_Ioo]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- $1$-periodicity of `constancyLocus G` when $G(x + 1) = G(x) + 1$. -/
theorem mem_constancyLocus_add_one_iff {G : ℝ → ℝ} (hG : ∀ x : ℝ, G (x + 1) = G x + 1)
    (x : ℝ) : x + 1 ∈ constancyLocus G ↔ x ∈ constancyLocus G := by
  constructor
  · rintro ⟨a, b, hx, hc⟩
    refine ⟨a - 1, b - 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun y hy z hz ↦ ?_⟩
    have heq := hc (y + 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (z + 1) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [hG y, hG z] at heq; linarith
  · rintro ⟨a, b, hx, hc⟩
    refine ⟨a + 1, b + 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun y hy z hz ↦ ?_⟩
    have heq := hc (y - 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (z - 1) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hy' := hG (y - 1); have hz' := hG (z - 1); rw [sub_add_cancel] at hy' hz'; linarith

/-- Connected components of `constancyLocus G` when $G(x + 1) = G(x) + 1$ are bounded open
intervals `(a, b)` of length $b - a \le 1$ on which $G$ is constant. -/
theorem connectedComponentIn_constancyLocus_eq_Ioo {G : ℝ → ℝ}
    (hG : ∀ x : ℝ, G (x + 1) = G x + 1) {x : ℝ} (hx : x ∈ constancyLocus G) :
    ∃ a b : ℝ, a < b ∧ b - a ≤ 1 ∧ connectedComponentIn (constancyLocus G) x = Set.Ioo a b ∧
      ∀ y ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, G y = G z := by
  set C := connectedComponentIn (constancyLocus G) x
  have hC_sub : C ⊆ constancyLocus G := connectedComponentIn_subset _ _
  have hC_open : IsOpen C := by
    rw [Metric.isOpen_iff]; intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_constancyLocus G) y (hC_sub hy)
    refine ⟨r, hr, fun z hz ↦ ?_⟩
    have hsub := (isPreconnected_Ioo :
      IsPreconnected (Set.Ioo (y - r) (y + r))).subset_connectedComponentIn
      (show y ∈ Set.Ioo (y - r) (y + r) from ⟨by linarith, by linarith⟩) fun w hw ↦ hball (by
        simp only [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2])
    have heq := connectedComponentIn_eq (show y ∈ connectedComponentIn (constancyLocus G) x from hy)
    change z ∈ connectedComponentIn (constancyLocus G) x; rw [heq]
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    exact hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hC_ord : OrdConnected C := isPreconnected_connectedComponentIn.ordConnected
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hconst : ∀ y ∈ C, G y = G x := fun y hy ↦ by
    let U := {y ∈ C | G y = G x}; let V := {y ∈ C | G y ≠ G x}
    have hUV : ∀ p : ℝ → Prop, (∀ y ∈ C, p y → ∃ a b, y ∈ Ioo a b ∧ ∀ z ∈ Ioo a b, p z) →
        IsOpen {y ∈ C | p y} := fun p hp ↦ by
      rw [isOpen_iff_mem_nhds]; rintro y ⟨hyC, hyp⟩; obtain ⟨a, b, hyab, hc⟩ := hp y hyC hyp
      exact mem_nhds_iff.mpr ⟨C ∩ Set.Ioo a b, fun z ⟨hzC, hzab⟩ ↦ ⟨hzC, hc z hzab⟩,
        hC_open.inter isOpen_Ioo, hyC, hyab⟩
    by_contra hyne
    obtain ⟨_, _, ⟨_, hzU⟩, ⟨_, hzV⟩⟩ := isPreconnected_connectedComponentIn U V
      (hUV _ fun y hyC hyx ↦ let ⟨a, b, hyab, hc⟩ := hC_sub hyC
        ⟨a, b, hyab, fun z hzab ↦ (hc z hzab y hyab).trans hyx⟩)
      (hUV _ fun y hyC hyx ↦ let ⟨a, b, hyab, hc⟩ := hC_sub hyC
        ⟨a, b, hyab, fun z hzab hzx ↦ hyx ((hc y hyab z hzab).trans hzx)⟩)
      (fun w hw ↦ if h : G w = G x then Or.inl ⟨hw, h⟩ else Or.inr ⟨hw, h⟩)
      ⟨x, hxC, hxC, rfl⟩ ⟨y, hy, hy, hyne⟩
    exact hzV hzU
  have hsep : ∀ u ∈ C, ∀ v ∈ C, v - u < 1 := fun u hu v hv ↦ by
    by_contra! hle; have hu1 : u + 1 ∈ C := hC_ord.out hu hv ⟨by linarith, by linarith⟩
    linarith [hG u, (hconst (u + 1) hu1).trans (hconst u hu).symm]
  have hC_ne : C.Nonempty := ⟨x, hxC⟩
  have hC_bddA : BddAbove C := ⟨x + 1, fun v hv ↦ by linarith [hsep x hxC v hv]⟩
  have hC_bddB : BddBelow C := ⟨x - 1, fun u hu ↦ by linarith [hsep u hu x hxC]⟩
  have hmem : ∀ y ∈ C, y ∈ Set.Ioo (sInf C) (sSup C) := fun y hy ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC_open y hy
    have hb : ∀ s : ℝ, |s| < r → y + s ∈ C := fun s hs ↦
      hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have h1 := hb (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
    have h2 := hb (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
    exact ⟨(csInf_le hC_bddB h1).trans_lt (by linarith),
      (by linarith : y < y + r / 2).trans_le (le_csSup hC_bddA h2)⟩
  have hsub : Set.Ioo (sInf C) (sSup C) ⊆ C := fun y hy ↦ by
    obtain ⟨u, hu, huy⟩ := (csInf_lt_iff hC_bddB hC_ne).mp hy.1
    obtain ⟨v, hv, hyv⟩ := (lt_csSup_iff hC_bddA hC_ne).mp hy.2
    exact hC_ord.out hu hv ⟨huy.le, hyv.le⟩
  refine ⟨sInf C, sSup C, (hmem x hxC).1.trans (hmem x hxC).2, ?_,
    Set.ext fun y ↦ ⟨hmem y, fun hy ↦ hsub hy⟩,
    fun y hy z hz ↦ (hconst y (hsub hy)).trans (hconst z (hsub hz)).symm⟩
  have hle : ∀ u ∈ C, sSup C - 1 ≤ u := fun u hu ↦ by
    have : sSup C ≤ u + 1 := csSup_le hC_ne fun v hv ↦ by linarith [hsep u hu v hv]
    linarith
  linarith [le_csInf hC_ne hle]

end MonotoneEnvelopesAndWaterLevel

section LiftedCyclesAndModifiedRotPoints

/-- Lifted cycle $(q, p)$ at $x \in \mathbb{R}$ for $F : \mathbb{R} \to \mathbb{R}$. -/
def IsLiftedCycle (F : ℝ → ℝ) (x : ℝ) (q : ℕ) (p : ℤ) : Prop :=
  0 < q ∧ F^[q] x = x + p ∧ ∀ d : ℕ, 0 < d → d < q → ∀ k : ℤ, F^[d] x ≠ x + k

lemma isLiftedCycle_def (F : ℝ → ℝ) (x : ℝ) (q : ℕ) (p : ℤ) : IsLiftedCycle F x q p =
    (0 < q ∧ F^[q] x = x + p ∧ ∀ d : ℕ, 0 < d → d < q → ∀ k : ℤ, F^[d] x ≠ x + k) := by rfl

@[grind =] lemma isLiftedCycle_iff (F : ℝ → ℝ) (x : ℝ) (q : ℕ) (p : ℤ) :
    IsLiftedCycle F x q p ↔
      0 < q ∧ F^[q] x = x + p ∧ ∀ d : ℕ, 0 < d → d < q → ∀ k : ℤ, F^[d] x ≠ x + k := Iff.rfl

theorem IsLiftedCycle.pos {F : ℝ → ℝ} {x : ℝ} {q : ℕ} {p : ℤ}
    (h : IsLiftedCycle F x q p) : 0 < q := h.1

theorem IsLiftedCycle.iterate_eq {F : ℝ → ℝ} {x : ℝ} {q : ℕ} {p : ℤ}
    (h : IsLiftedCycle F x q p) : F^[q] x = x + p := h.2.1

/-- Equivalence between `IsLiftedCycle` and minimal circle period on `UnitAddCircle`. -/
theorem CircleDeg1Map.isLiftedCycle_iff_minimalPeriod (F : CircleDeg1Map) (x : ℝ) (q : ℕ) (p : ℤ) :
    IsLiftedCycle F x q p ↔
      0 < q ∧ minimalPeriod F.toCircle (x : UnitAddCircle) = q ∧ F^[q] x = x + p := by
  constructor
  · rintro ⟨hq, hFq, hmin⟩
    have hper : IsPeriodicPt F.toCircle q (x : UnitAddCircle) := by
      rw [IsPeriodicPt, IsFixedPt, F.toCircle_iterate_coe, hFq]
      exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (x + p) x).mpr ⟨p, by ring⟩
    refine ⟨hq, le_antisymm (hper.minimalPeriod_le hq) ?_, hFq⟩
    by_contra! hlt
    have hmper : IsPeriodicPt F.toCircle (minimalPeriod F.toCircle (x : UnitAddCircle))
        (x : UnitAddCircle) := isPeriodicPt_minimalPeriod _ _
    rw [IsPeriodicPt, IsFixedPt, F.toCircle_iterate_coe] at hmper
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ x).mp hmper
    exact hmin _ (hper.minimalPeriod_pos hq) hlt k (by linarith)
  · rintro ⟨hq, hmp, hFq⟩; refine ⟨hq, hFq, fun d hd hlt k hkd ↦ ?_⟩
    have hper : IsPeriodicPt F.toCircle d (x : UnitAddCircle) := by
      rw [IsPeriodicPt, IsFixedPt, F.toCircle_iterate_coe, hkd]
      exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (x + k) x).mpr ⟨k, by ring⟩
    have := hper.minimalPeriod_le hd; omega

private lemma CircleDeg1Map.iterate_add_int (F : CircleDeg1Map) (r : ℕ) (y : ℝ) (k : ℤ) :
    F^[r] (y + k) = F^[r] y + k := by
  induction r with | zero => simp | succ m ih => simp [iterate_succ_apply', ih]

private lemma CircleDeg1Map.iterate_mul_of_eq_add_int (F : CircleDeg1Map) {x : ℝ} {q : ℕ} {p : ℤ}
    (hFq : F^[q] x = x + p) (k : ℕ) : F^[k * q] x = x + ((k : ℤ) * p : ℤ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm (m * q) q, iterate_add_apply, ih, F.iterate_add_int, hFq]
    push_cast; ring

/-- Every lifted cycle $(q, p)$ of $F \in \mathcal{L}_1$ has pointwise rotation number $p / q$. -/
theorem CircleDeg1Map.tendsto_rotNum_of_isLiftedCycle (F : CircleDeg1Map) {x : ℝ} {q : ℕ} {p : ℤ}
    (h : IsLiftedCycle F x q p) :
    Filter.Tendsto (fun n : ℕ ↦ (F^[n] x - x) / (n : ℝ)) Filter.atTop (𝓝 ((p : ℝ) / q)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr h.pos
  set C : ℝ := q * (dist F 1 + |(p : ℝ) / q|)
  have hC_nn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg q) (add_nonneg dist_nonneg (abs_nonneg _))
  have hC : ∀ n : ℕ, 0 < n → |(F^[n] x - x) / (n : ℝ) - (p : ℝ) / q| ≤ C / n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set k : ℕ := n / q; set r : ℕ := n % q
    have hdiv : r + k * q = n := by rw [add_comm, mul_comm]; exact Nat.div_add_mod n q
    have hFn : F^[n] x = F^[r] x + ((k : ℤ) * p : ℤ) := by
      rw [← hdiv, iterate_add_apply, F.iterate_mul_of_eq_add_int h.iterate_eq k, F.iterate_add_int]
    have hsub : (F^[n] x - x) / (n : ℝ) - (p : ℝ) / q =
        ((F^[r] x - x) - (r : ℝ) * ((p : ℝ) / q)) / (n : ℝ) := by
      rw [hFn]
      have hcast : (n : ℝ) = (r : ℝ) + (k : ℝ) * (q : ℝ) := by exact_mod_cast hdiv.symm
      field_simp [hn_pos.ne', hq_pos.ne']; rw [hcast]; push_cast; ring
    rw [hsub, abs_div, abs_of_pos hn_pos]; gcongr
    have h2 : |(r : ℝ) * ((p : ℝ) / q)| = (r : ℝ) * |(p : ℝ) / q| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    have hr_le : (r : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n h.pos).le
    calc |F^[r] x - x - (r : ℝ) * ((p : ℝ) / q)|
        ≤ |F^[r] x - x| + |(r : ℝ) * ((p : ℝ) / q)| := abs_sub _ _
      _ ≤ (r : ℝ) * dist F 1 + (r : ℝ) * |(p : ℝ) / q| :=
          add_le_add (F.abs_iterate_sub_le r x) h2.le
      _ = (r : ℝ) * (dist F 1 + |(p : ℝ) / q|) := by ring
      _ ≤ C := by dsimp only [C]; gcongr
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε); refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hC_nn hε.le) hN
  have hle : C / n ≤ C / N := by gcongr; exact_mod_cast le_trans (le_max_left _ _) hn
  rw [Real.dist_eq]; refine (hC n (le_trans (le_max_right _ _) hn)).trans_lt (hle.trans_lt ?_)
  rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hε] at hN; linarith

theorem CircleDeg1Map.hasRotNum_of_isLiftedCycle (F : CircleDeg1Map) {x : ℝ} {q : ℕ} {p : ℤ}
    (h : IsLiftedCycle F x q p) : HasRotNum F x :=
  (hasRotNum_of_tendsto (F.tendsto_rotNum_of_isLiftedCycle h)).1

/-- Rotation number of a lifted cycle $(q, p)$ equals $p / q$. -/
theorem CircleDeg1Map.rotNum_of_isLiftedCycle (F : CircleDeg1Map) {x : ℝ} {q : ℕ} {p : ℤ}
    (h : IsLiftedCycle F x q p) : rotNum F x = (p : ℝ) / q :=
  (hasRotNum_of_tendsto (F.tendsto_rotNum_of_isLiftedCycle h)).2

/-- Vertical Sharkovsky prong level attached at each point of $\mathbb{R}$ in $\mathbb{M}$. -/
inductive ModifiedRotProng : Type
  | zero : ModifiedRotProng
  | fin (m : ℕ) (hm : 1 ≤ m) : ModifiedRotProng
  | twoPowInfty : ModifiedRotProng
  deriving DecidableEq

/-- The modified rotation space $\mathbb{M} = \mathbb{R} \times \mathcal{P}$. -/
abbrev ModifiedRotPoint : Type := ℝ × ModifiedRotProng

namespace ModifiedRotProng

/-- Order-embedding code from `ModifiedRotProng` into a lexicographic sum. -/
def toLexCode (a : ModifiedRotProng) : (Unit ⊕ₗ ℕ) ⊕ₗ (Unit ⊕ₗ (ℕ ×ₗ ℕ)ᵒᵈ) :=
  match a with
  | .zero => Sum.inlₗ (Sum.inlₗ ())
  | .fin m _ => if oddPart m = 1 then Sum.inlₗ (Sum.inrₗ (dyadicValuation m))
      else Sum.inrₗ (Sum.inrₗ (OrderDual.toDual (toLex (dyadicValuation m, oddPart m))))
  | .twoPowInfty => Sum.inrₗ (Sum.inlₗ ())

theorem toLexCode_injective : Injective toLexCode := by
  intro a b hab; cases a <;> cases b <;> dsimp only [toLexCode] at hab
  · rfl
  · split_ifs at hab <;>
      [exact absurd (ofLex_inj.mp (Sum.inl.inj (ofLex_inj.mp hab))) Sum.inl_ne_inr;
       exact absurd (ofLex_inj.mp hab) Sum.inl_ne_inr]
  · exact absurd (ofLex_inj.mp hab) Sum.inl_ne_inr
  · split_ifs at hab <;>
      [exact absurd (ofLex_inj.mp (Sum.inl.inj (ofLex_inj.mp hab))) Sum.inr_ne_inl;
       exact absurd (ofLex_inj.mp hab) Sum.inr_ne_inl]
  · rename_i n hn m hm; split_ifs at hab with hn1 hm1 hm1
    · have hv : dyadicValuation n = dyadicValuation m := by simpa using hab
      have heq := (oddPart_eq_one_iff.mp hn1).trans
        ((congrArg (2 ^ ·) hv).trans (oddPart_eq_one_iff.mp hm1).symm)
      subst heq; rfl
    · exact absurd (ofLex_inj.mp hab) Sum.inl_ne_inr
    · exact absurd (ofLex_inj.mp hab) Sum.inr_ne_inl
    · have hp : (dyadicValuation n, oddPart n) = (dyadicValuation m, oddPart m) := by
        simpa using hab
      have heq := eq_of_dyadicValuation_eq_of_oddPart_eq (Prod.mk.inj hp).1 (Prod.mk.inj hp).2
      subst heq; rfl
  · split_ifs at hab <;> [exact absurd (ofLex_inj.mp hab) Sum.inl_ne_inr;
      exact absurd (ofLex_inj.mp (Sum.inr.inj (ofLex_inj.mp hab))) Sum.inr_ne_inl]
  · exact absurd (ofLex_inj.mp hab) Sum.inr_ne_inl
  · split_ifs at hab <;> [exact absurd (ofLex_inj.mp hab) Sum.inr_ne_inl;
      exact absurd (ofLex_inj.mp (Sum.inr.inj (ofLex_inj.mp hab))) Sum.inl_ne_inr]
  · rfl

/-- Total linear order on `ModifiedRotProng` with `zero` at the bottom and `fin 3` at the top. -/
instance instLinearOrder : LinearOrder ModifiedRotProng :=
  LinearOrder.lift' toLexCode toLexCode_injective

@[simp, grind =] theorem fin_le_fin_iff_sharkovskiiLe {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    fin n hn ≤ fin m hm ↔ SharkovskiiLe m n := by
  change toLexCode (fin n hn) ≤ toLexCode (fin m hm) ↔ _
  simp only [toLexCode, sharkovskiiLe_iff]
  have := oddPart_pos (by omega : n ≠ 0); have := oddPart_pos (by omega : m ≠ 0)
  split_ifs with hn1 hm1 hm1
  · simp only [Sum.Lex.inl_le_inl_iff, Sum.Lex.inr_le_inr_iff]; constructor
    · intro hv; refine ⟨hm, hn, ?_⟩
      rcases lt_or_eq_of_le hv with hlt | heq
      · exact Or.inr ⟨hm, hn, Or.inr (Or.inr ⟨hm1, hn1, hlt⟩)⟩
      · exact Or.inl (eq_of_dyadicValuation_eq_of_oddPart_eq heq.symm (hm1.trans hn1.symm))
    · rintro ⟨-, -, rfl | ⟨-, -, ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, hlt⟩⟩⟩
      exacts [le_rfl, by omega, by omega, hlt.le]
  · simp only [Sum.Lex.inl_le_inr, true_iff]
    exact ⟨hm, hn, Or.inr ⟨hm, hn, Or.inr (Or.inl ⟨by omega, hn1⟩)⟩⟩
  · simp only [Sum.Lex.not_inr_le_inl, false_iff]
    rintro ⟨-, -, rfl | ⟨-, -, ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩⟩⟩ <;> omega
  · simp only [Sum.Lex.inr_le_inr_iff, OrderDual.toDual_le_toDual]; constructor
    · intro hlex; simp only [Prod.Lex.le_iff, ofLex_toLex] at hlex; refine ⟨hm, hn, ?_⟩
      rcases hlex with hlt | ⟨heqv, hodd⟩
      · exact Or.inr ⟨hm, hn, Or.inl ⟨by omega, by omega, Or.inl hlt⟩⟩
      · rcases lt_or_eq_of_le hodd with hlt | heqo
        · exact Or.inr ⟨hm, hn, Or.inl ⟨by omega, by omega, Or.inr ⟨heqv, hlt⟩⟩⟩
        · exact Or.inl (eq_of_dyadicValuation_eq_of_oddPart_eq heqv heqo)
    · rintro ⟨-, -, rfl | ⟨-, -, ⟨_, _, h1 | ⟨heqv, hodd⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩⟩
      exacts [le_rfl, Prod.Lex.le_iff.mpr (Or.inl h1),
        Prod.Lex.le_iff.mpr (Or.inr ⟨by simpa using heqv, hodd.le⟩), by omega, by omega]

/-- Bounded order on `ModifiedRotProng` (`⊥ = zero`, `⊤ = fin 3`). -/
instance instBoundedOrder : BoundedOrder ModifiedRotProng where
  bot := .zero
  bot_le a := by
    change toLexCode .zero ≤ toLexCode a
    cases a with
    | zero => exact le_rfl
    | fin m hm => dsimp only [toLexCode]; split_ifs <;> simp
    | twoPowInfty => exact Sum.Lex.inl_le_inr _ _
  top := .fin 3 (by decide)
  le_top a := by
    change toLexCode a ≤ toLexCode (.fin 3 (by decide))
    cases a with
    | zero => dsimp only [toLexCode]; split_ifs <;> simp
    | twoPowInfty =>
      dsimp only [toLexCode]
      have h3 : oddPart 3 = 3 := oddPart_two_pow_mul_of_odd 0 (m := 3) (by decide)
      simp [h3]
    | fin m hm =>
      change fin m hm ≤ fin 3 (by decide)
      rw [fin_le_fin_iff_sharkovskiiLe hm (by decide)]; exact sharkovskiiLe_of_three hm

/-- Sharkovsky tail membership: `x.MemTail a` holds when `x` lies between `zero` and `a`. -/
def MemTail (x a : ModifiedRotProng) : Prop :=
  match x, a with
  | .zero, _ => True
  | .fin _ _, .zero => False
  | .fin n _, .fin m _ => SharkovskiiLe m n
  | .fin n _, .twoPowInfty => oddPart n = 1
  | .twoPowInfty, .zero => False
  | .twoPowInfty, .fin m _ => 1 < oddPart m
  | .twoPowInfty, .twoPowInfty => True

@[simp] lemma zero_memTail (a : ModifiedRotProng) : zero.MemTail a := trivial

@[simp, grind =] lemma memTail_zero_iff (x : ModifiedRotProng) : x.MemTail zero ↔ x = zero := by
  cases x <;> simp [MemTail]

@[simp, grind =] lemma fin_memTail_fin_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (fin n hn).MemTail (fin m hm) ↔ SharkovskiiLe m n := Iff.rfl

@[simp, grind =] lemma fin_memTail_twoPowInfty_iff {n : ℕ} (hn : 1 ≤ n) :
    (fin n hn).MemTail twoPowInfty ↔ oddPart n = 1 := Iff.rfl

@[simp, grind =] lemma twoPowInfty_memTail_fin_iff {m : ℕ} (hm : 1 ≤ m) :
    twoPowInfty.MemTail (fin m hm) ↔ 1 < oddPart m := Iff.rfl

@[simp] lemma twoPowInfty_memTail_twoPowInfty : twoPowInfty.MemTail twoPowInfty := trivial

/-- Sharkovsky tail membership coincides with `≤` on `ModifiedRotProng`. -/
theorem memTail_iff_le {x a : ModifiedRotProng} : x.MemTail a ↔ x ≤ a := by
  cases x with
  | zero => exact iff_of_true (zero_memTail a) (bot_le (a := a))
  | twoPowInfty =>
    cases a with
    | zero => change False ↔ toLexCode .twoPowInfty ≤ toLexCode .zero; simp [toLexCode]
    | twoPowInfty => simp [MemTail]
    | fin m hm =>
      change 1 < oddPart m ↔ toLexCode .twoPowInfty ≤ toLexCode (.fin m hm)
      have := oddPart_pos (by omega : m ≠ 0)
      dsimp only [toLexCode]; split_ifs with h1 <;> simp [h1]; omega
  | fin n hn =>
    cases a with
    | zero => change False ↔ toLexCode (.fin n hn) ≤ toLexCode .zero
              dsimp only [toLexCode]; split_ifs <;> simp
    | fin m hm => exact (fin_le_fin_iff_sharkovskiiLe hn hm).symm
    | twoPowInfty =>
      change oddPart n = 1 ↔ toLexCode (.fin n hn) ≤ toLexCode .twoPowInfty
      have := oddPart_pos (by omega : n ≠ 0)
      dsimp only [toLexCode]; split_ifs with h1 <;> simp [h1]

theorem memTail_refl (a : ModifiedRotProng) : a.MemTail a := memTail_iff_le.mpr le_rfl

theorem memTail_trans {a b c : ModifiedRotProng} (hab : a.MemTail b) (hbc : b.MemTail c) :
    a.MemTail c := memTail_iff_le.mpr ((memTail_iff_le.mp hab).trans (memTail_iff_le.mp hbc))

end ModifiedRotProng

/-- Modified convex hull $\mathrm{conv}_{\mathbb{M}}(S)$ in `ModifiedRotPoint`. -/
def mrpConvexHull (S : Set ModifiedRotPoint) : Set ModifiedRotPoint :=
  {p : ModifiedRotPoint |
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁.1 < p.1 ∧ p.1 < p₂.1 ∧
      (p.2 = .zero ∨ ∃ r : ℚ, (r : ℝ) = p.1)) ∨
    (∃ p₀ ∈ S, p₀.1 = p.1 ∧ p.2.MemTail p₀.2)}

lemma mrpConvexHull_def (S : Set ModifiedRotPoint) : mrpConvexHull S = {p : ModifiedRotPoint |
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁.1 < p.1 ∧ p.1 < p₂.1 ∧
      (p.2 = .zero ∨ ∃ r : ℚ, (r : ℝ) = p.1)) ∨
    (∃ p₀ ∈ S, p₀.1 = p.1 ∧ p.2.MemTail p₀.2)} := by rfl

@[grind =] lemma mem_mrpConvexHull_iff (S : Set ModifiedRotPoint) (p : ModifiedRotPoint) :
    p ∈ mrpConvexHull S ↔
      (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁.1 < p.1 ∧ p.1 < p₂.1 ∧
        (p.2 = .zero ∨ ∃ r : ℚ, (r : ℝ) = p.1)) ∨
      (∃ p₀ ∈ S, p₀.1 = p.1 ∧ p.2.MemTail p₀.2) := Iff.rfl

/-- Extensivity of `mrpConvexHull`. -/
theorem subset_mrpConvexHull (S : Set ModifiedRotPoint) : S ⊆ mrpConvexHull S := fun p hp ↦
  Or.inr ⟨p, hp, rfl, p.2.memTail_refl⟩

/-- Monotonicity of `mrpConvexHull`. -/
theorem mrpConvexHull_mono {S T : Set ModifiedRotPoint} (hST : S ⊆ T) :
    mrpConvexHull S ⊆ mrpConvexHull T := by
  rintro p (⟨p₁, hp₁, p₂, hp₂, h1, h2, hq⟩ | ⟨p₀, hp₀, hx, ht⟩)
  · exact Or.inl ⟨p₁, hST hp₁, p₂, hST hp₂, h1, h2, hq⟩
  · exact Or.inr ⟨p₀, hST hp₀, hx, ht⟩

/-- Idempotence of `mrpConvexHull`. -/
@[simp, grind =] theorem mrpConvexHull_idem (S : Set ModifiedRotPoint) :
    mrpConvexHull (mrpConvexHull S) = mrpConvexHull S := by
  refine subset_antisymm ?_ (subset_mrpConvexHull _)
  rintro p (⟨p₁, hp₁, p₂, hp₂, h1, h2, hq⟩ | ⟨p₀, hp₀, hxp, ht⟩)
  · rcases hp₁ with ⟨q₁, hq₁, _, _, h11, _, _⟩ | ⟨q₁, hq₁, h11, _⟩ <;>
      rcases hp₂ with ⟨_, _, q₂, hq₂, _, h22, _⟩ | ⟨q₂, hq₂, h22, _⟩
    exacts [Or.inl ⟨q₁, hq₁, q₂, hq₂, h11.trans h1, h2.trans h22, hq⟩,
      Or.inl ⟨q₁, hq₁, q₂, hq₂, h11.trans h1, h22 ▸ h2, hq⟩,
      Or.inl ⟨q₁, hq₁, q₂, hq₂, h11 ▸ h1, h2.trans h22, hq⟩,
      Or.inl ⟨q₁, hq₁, q₂, hq₂, h11 ▸ h1, h22 ▸ h2, hq⟩]
  · rcases hp₀ with ⟨q₁, hq₁, q₂, hq₂, h1, h2, hq⟩ | ⟨q₀, hq₀, hxq, htp⟩
    · refine Or.inl ⟨q₁, hq₁, q₂, hq₂, hxp ▸ h1, hxp ▸ h2, ?_⟩
      rcases hq with hzero | hrat
      · left; rcases hp2 : p.2 with _ | ⟨_, _⟩ | _ <;> simp_all [ModifiedRotProng.MemTail]
      · right; rwa [← hxp]
    · exact Or.inr ⟨q₀, hq₀, hxq.trans hxp, ModifiedRotProng.memTail_trans ht htp⟩

/-- Modified rotation set $L(F) \subseteq \mathbb{M}$ of a map $F : \mathbb{R} \to \mathbb{R}$. -/
def mrpSet (F : ℝ → ℝ) : Set ModifiedRotPoint :=
  {p : ModifiedRotPoint |
    match p.2 with
    | .zero => p.1 ∈ rotSet F
    | .fin m _ => ∃ (y : ℝ) (q : ℕ) (p' : ℤ),
        IsLiftedCycle F y q p' ∧ p.1 = (p' : ℝ) / q ∧ m = Nat.gcd p'.natAbs q
    | .twoPowInfty => ∀ k : ℕ, ∃ (y : ℝ) (q : ℕ) (p' : ℤ),
        IsLiftedCycle F y q p' ∧ p.1 = (p' : ℝ) / q ∧ 2 ^ k = Nat.gcd p'.natAbs q}

@[simp, grind =] lemma mem_mrpSet_zero_iff (F : ℝ → ℝ) (x : ℝ) :
    ((x, .zero) : ModifiedRotPoint) ∈ mrpSet F ↔ x ∈ rotSet F := Iff.rfl

@[grind =] lemma mem_mrpSet_fin_iff (F : ℝ → ℝ) (x : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ((x, .fin m hm) : ModifiedRotPoint) ∈ mrpSet F ↔ ∃ (y : ℝ) (q : ℕ) (p' : ℤ),
      IsLiftedCycle F y q p' ∧ x = (p' : ℝ) / q ∧ m = Nat.gcd p'.natAbs q := Iff.rfl

@[grind =] lemma mem_mrpSet_twoPowInfty_iff (F : ℝ → ℝ) (x : ℝ) :
    ((x, .twoPowInfty) : ModifiedRotPoint) ∈ mrpSet F ↔
      ∀ k : ℕ, ((x, .fin (2 ^ k) Nat.one_le_two_pow) : ModifiedRotPoint) ∈ mrpSet F := Iff.rfl

/-- Every lifted cycle contributes a point to `mrpSet F`. -/
theorem mem_mrpSet_fin_of_isLiftedCycle {F : ℝ → ℝ} {y : ℝ} {q : ℕ} {p' : ℤ}
    (h : IsLiftedCycle F y q p') : (((p' : ℝ) / q, .fin (Nat.gcd p'.natAbs q)
      (Nat.gcd_pos_of_pos_right p'.natAbs h.pos)) : ModifiedRotPoint) ∈ mrpSet F :=
  ⟨y, q, p', h, rfl, rfl⟩

/-- Nonzero prong entries in `mrpSet F` always lie over rational first coordinates. -/
theorem isRat_of_mem_mrpSet_ne_zero {F : ℝ → ℝ} {p : ModifiedRotPoint}
    (hp : p ∈ mrpSet F) (hne : p.2 ≠ .zero) : ∃ r : ℚ, (r : ℝ) = p.1 := by
  rcases p with ⟨x, prong⟩; cases prong with
  | zero => exact (hne rfl).elim
  | fin _ _ => obtain ⟨_, q, p', _, rfl, _⟩ := hp; exact ⟨(p' : ℚ) / (q : ℚ), by push_cast; rfl⟩
  | twoPowInfty =>
    obtain ⟨_, q, p', _, rfl, _⟩ := (mem_mrpSet_twoPowInfty_iff F x).mp hp 0
    exact ⟨(p' : ℚ) / (q : ℚ), by push_cast; rfl⟩

end LiftedCyclesAndModifiedRotPoints

section Witnesses

namespace CircleDeg1Map

private lemma tendsto_translate (α x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((translate α)^[n] x - x) / (n : ℝ)) Filter.atTop (𝓝 α) := by
  have heq : (fun n : ℕ ↦ ((translate α)^[n] x - x) / (n : ℝ)) =ᶠ[Filter.atTop] fun _ ↦ α :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only; rw [translate_iterate, add_sub_cancel_right,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]⟩
  exact tendsto_const_nhds.congr' heq.symm

@[simp, grind =] theorem rotNum_translate (α x : ℝ) : rotNum (translate α) x = α :=
  (hasRotNum_of_tendsto (tendsto_translate α x)).2

@[simp, grind =] theorem rotSet_translate (α : ℝ) : rotSet (translate α) = {α} := by
  ext ρ; refine ⟨fun ⟨x, _, h⟩ ↦ by simpa using h.symm, fun h ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp h]
  exact ⟨0, (hasRotNum_of_tendsto (tendsto_translate α 0)).1, rotNum_translate α 0⟩

/-- Negative/irrational witness: an irrational rigid translation has `mrpSet` equal to
`{(α, .zero)}`. -/
theorem mrpSet_translate_irrational {α : ℝ} (hα : Irrational α) :
    mrpSet (translate α) = {(α, .zero)} := by
  ext ⟨x, prong⟩; cases prong with
  | zero => simp [rotSet_translate]
  | fin m hm =>
    refine iff_of_false ?_ (by simp); rintro ⟨y, q, p', hcyc, rfl, -⟩
    exact hα ⟨(p' : ℚ) / q, by
      have heq := hcyc.iterate_eq; rw [translate_iterate] at heq
      have hne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcyc.pos.ne'
      push_cast; field_simp [hne]; linarith⟩
  | twoPowInfty =>
    refine iff_of_false ?_ (by simp); intro hall
    obtain ⟨y, q, p', hcyc, hx, -⟩ := (mem_mrpSet_twoPowInfty_iff _ x).mp hall 0
    exact hα ⟨(p' : ℚ) / q, by
      have heq := hcyc.iterate_eq; rw [translate_iterate] at heq
      have hne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcyc.pos.ne'
      dsimp only at hx; push_cast; field_simp [hne]; linarith⟩

/-- Positive/negative lifted-cycle witness on `translate (1 / 2)`. -/
theorem isLiftedCycle_translate_half :
    IsLiftedCycle (translate (1 / 2)) 0 2 1 ∧ ¬ IsLiftedCycle (translate (1 / 2)) 0 4 2 := by
  refine ⟨⟨by decide, by norm_num [translate_iterate], fun d hd hlt k hk ↦ ?_⟩, fun h ↦ ?_⟩
  · have hd1 : d = 1 := by omega
    subst hd1; rw [iterate_one, translate_apply, add_zero, zero_add] at hk
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  · exact h.2.2 2 (by decide) (by decide) 1 (by norm_num [translate_iterate])

/-- Sine-perturbed continuous degree-one lift $S_\varepsilon(x) = x + \varepsilon \sin(2\pi x)$. -/
noncomputable def sineLift (ε : ℝ) : CircleDeg1Map where
  toFun x := x + ε * Real.sin (2 * Real.pi * x)
  continuous' := by fun_prop
  map_add_one' x := by
    have hsin : Real.sin (2 * Real.pi * (x + 1)) = Real.sin (2 * Real.pi * x) := by
      rw [mul_add, mul_one, Real.sin_add_two_pi]
    rw [hsin]; ring

@[simp, grind =] lemma sineLift_apply (ε x : ℝ) :
    sineLift ε x = x + ε * Real.sin (2 * Real.pi * x) := by rfl

/-- Exact distance $d_\infty(S_\varepsilon, \mathrm{id}) = |\varepsilon|$. -/
theorem dist_sineLift_one (ε : ℝ) : dist (sineLift ε) 1 = |ε| := by
  refine le_antisymm (dist_le_iff.mpr fun x ↦ ?_) ?_
  · rw [coe_one, id, sineLift_apply, add_sub_cancel_left, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
  · have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have h := abs_sub_le_dist (sineLift ε) 1 (1 / 4)
    simp only [coe_one, id, sineLift_apply, add_sub_cancel_left, abs_mul] at h
    rw [hsin, abs_one, mul_one] at h; exact h

private lemma sineLift_one_quarter : sineLift 1 (1 / 4) = 5 / 4 := by
  rw [sineLift_apply, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

private lemma sineLift_one_three_quarters : sineLift 1 (3 / 4) = -1 / 4 := by
  rw [sineLift_apply, show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

/-- Non-monotone lift witness: $S_1$ is not monotone and has $(S_1)_\ell \ne (S_1)_u$. -/
theorem not_monotone_sineLift_one : ¬ Monotone (sineLift 1) := fun hmono ↦ by
  linarith [hmono (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4), sineLift_one_quarter,
    sineLift_one_three_quarters]

theorem lowerBoundMap_sineLift_one_ne_upperBoundMap_sineLift_one :
    lowerBoundMap (sineLift 1) ≠ upperBoundMap (sineLift 1) := fun heq ↦ by
  have hl := (lowerBoundMap_le (sineLift 1) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)).trans_eq
    sineLift_one_three_quarters
  have hu := sineLift_one_quarter.symm.le.trans (coe_le_upperBoundMap (sineLift 1) (1 / 4))
  linarith [DFunLike.congr_fun heq (1 / 4)]

/-- Piecewise-linear monotone collapse lift $C(x) = x - \|e(x)\|$, vanishing on $[0, 1/2]$. -/
noncomputable def flatCollapseLift : CircleDeg1Map where
  toFun x := x - ‖(x : UnitAddCircle)‖
  continuous' := by fun_prop
  map_add_one' x := by rw [AddCircle.coe_add_period]; ring

@[simp, grind =] lemma flatCollapseLift_apply (x : ℝ) :
    flatCollapseLift x = x - ‖(x : UnitAddCircle)‖ := by rfl

/-- Positive constancy-locus witness on `flatCollapseLift`. -/
theorem Ioo_subset_constancyLocus_flatCollapseLift :
    Set.Ioo (0 : ℝ) (1 / 2) ⊆ constancyLocus flatCollapseLift := fun x hx ↦
  ⟨0, 1 / 2, hx, fun y hy z hz ↦ by
    have hnorm : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ‖(t : UnitAddCircle)‖ = t := fun t ht ↦ by
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩), abs_of_pos ht.1]
    simp only [flatCollapseLift_apply, hnorm y hy, hnorm z hz, sub_self]⟩

end CircleDeg1Map

/-- Negative constancy-locus witness: the identity map on $\mathbb{R}$ has empty constancy locus. -/
theorem constancyLocus_id : constancyLocus id = ∅ := by
  ext x; simp only [mem_constancyLocus_iff, mem_empty_iff_false, iff_false]
  rintro ⟨a, b, hx, hc⟩
  have heq := hc ((a + x) / 2) ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩ x hx
  simp only [id_eq] at heq; linarith [hx.1]

end Witnesses

end PaperLib.Dynamics
