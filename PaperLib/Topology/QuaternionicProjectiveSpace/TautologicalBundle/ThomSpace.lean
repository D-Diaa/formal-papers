module

public import PaperLib.Topology.QuaternionicProjectiveSpace.Projectivization
public import PaperLib.Topology.QuaternionicProjectiveSpace.TautologicalBundle.Basic

/-!
# Atiyah–James Thom Space Homeomorphism for the Tautological Bundle

Building on `PaperLib.Topology.QuaternionicProjectiveSpace.TautologicalBundle.Basic`, this
module constructs the Atiyah–James open topological embedding
$\alpha_n : E(\gamma_{\mathbb{H}}^n) \hookrightarrow \mathbb{HP}^{n+1} \setminus \{[e_{n+1}]\}$
via the normalized sphere lift
$(u, x) \mapsto (1 + \|x\|^2)^{-1/2}(u, \langle x, u \rangle_{\mathbb{H}})$
and its explicit truncation-projection inverse, and extends it to the canonical Thom space
homeomorphism $\mathrm{Th}(\gamma_{\mathbb{H}}^n) = E(\gamma_{\mathbb{H}}^n)^+ \simeq_t
\mathbb{HP}^{n+1}$.

## Main declarations

- `TauCeti.QuaternionicProjectiveSpace.thomSphereLift`,
  `TauCeti.QuaternionicProjectiveSpace.norm_thomSphereLift_eq_one`, and
  `TauCeti.QuaternionicProjectiveSpace.thomSphereLift_op_smul`: the Atiyah–James sphere lift, its
  unit-norm property on tautological fibers, and right-$S^3$ equivariance.
- `TauCeti.QuaternionicProjectiveSpace.thomOpenMap`,
  `TauCeti.QuaternionicProjectiveSpace.thomOpenMap_tautologicalZeroSection`,
  `TauCeti.QuaternionicProjectiveSpace.continuous_thomOpenMap`,
  `TauCeti.QuaternionicProjectiveSpace.thomOpenHomeomorph`,
  `TauCeti.QuaternionicProjectiveSpace.isOpenEmbedding_thomOpenMap`, and
  `TauCeti.QuaternionicProjectiveSpace.range_thomOpenMap`: the Atiyah–James open topological
  embedding $E(\gamma_{\mathbb{H}}^n) \hookrightarrow \mathbb{HP}^{n+1} \setminus \{[e_{n+1}]\}$,
  agreeing with `hyperplaneInclusion n` along `tautologicalZeroSection n`.
- `TauCeti.QuaternionicProjectiveSpace.thomSpaceHomeomorph`,
  `TauCeti.QuaternionicProjectiveSpace.thomSpaceHomeomorph_coe`, and
  `TauCeti.QuaternionicProjectiveSpace.thomSpaceHomeomorph_infty`: the canonical homeomorphism
  `OnePoint (tautologicalTotalSpace n) ≃ₜ QuaternionicProjectiveSpace (n + 1)` extending
  `thomOpenMap n` by sending $\infty$ to $[e_{n+1}]$.
-/

public section

noncomputable section

open Metric MulOpposite OnePoint Set Topology
open scoped OnePoint Quaternion RightActions

namespace TauCeti

namespace QuaternionicProjectiveSpace

section ThomSpace

variable {n : ℕ}

/-- The **Atiyah–James sphere lift** `(1 + ‖x‖ ^ 2)⁻¹/² • (u, quatInner x u)` sending a unit
representative `u ∈ S⁴ⁿ⁺³` and vector `x ∈ ℍⁿ⁺¹` into `ℍⁿ⁺²`. -/
def thomSphereLift (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ :=
  (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ •
    WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u.1) (quatInner x u.1))

/-- Unfolding formula for `thomSphereLift`. -/
theorem thomSphereLift_def (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    thomSphereLift u x = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ •
      WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u.1) (quatInner x u.1)) := by
  rfl

/-- On the first `n + 1` indices, `thomSphereLift u x` scales `u.1` by `(√(1 + ‖x‖²))⁻¹`. -/
@[simp, grind =]
theorem thomSphereLift_castSucc (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) (i : Fin (n + 1)) :
    thomSphereLift u x i.castSucc = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • u.1 i := by
  simp [thomSphereLift]

/-- At the last index `Fin.last (n + 1)`, `thomSphereLift u x` equals
`(√(1 + ‖x‖²))⁻¹ • quatInner x u.1`. -/
@[simp, grind =]
theorem thomSphereLift_last (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    thomSphereLift u x (Fin.last (n + 1)) = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • quatInner x u.1 := by
  simp [thomSphereLift]

/-- Evaluating `thomSphereLift u` at `0` appends a zero last coordinate to `u.1`. -/
@[simp, grind =]
theorem thomSphereLift_zero (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    thomSphereLift u 0 = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u.1) 0) := by
  simp [thomSphereLift]

/-- `thomSphereLift u x` is nowhere zero because its first `n + 1` coordinates scale `u ∈ S⁴ⁿ⁺³`. -/
theorem thomSphereLift_ne_zero (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) : thomSphereLift u x ≠ 0 := by
  refine smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') ?_
  intro h0
  have hsq : ‖(WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u.1) (quatInner x u.1)) :
      PiLp 2 fun _ : Fin (n + 2) ↦ ℍ)‖ ^ 2 = 1 + ‖quatInner x u.1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← PiLp.norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.1 u.2, one_pow]
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [sq_nonneg ‖quatInner x u.1‖]

/-- When `(mk n u, x) ∈ tautologicalTotalSpace n`, `thomSphereLift u x` has unit Euclidean norm. -/
theorem norm_thomSphereLift_eq_one {u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1}
    {x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ}
    (hx : (mk n u, x) ∈ tautologicalTotalSpace n) :
    ‖thomSphereLift u x‖ = 1 := by
  have hxu : x = u.1 <• quatInner u.1 x :=
    (mk_mem_tautologicalTotalSpace_iff_eq_smul_quatInner u x).1 hx
  have hqnorm : ‖quatInner x u.1‖ = ‖x‖ := by
    calc
      ‖quatInner x u.1‖ = ‖star (quatInner u.1 x)‖ := by rw [star_quatInner]
      _ = ‖quatInner u.1 x‖ := Quaternion.norm_star _
      _ = ‖u.1 <• quatInner u.1 x‖ := by
            rw [norm_smul, norm_op, mem_sphere_zero_iff_norm.1 u.2, mul_one]
      _ = ‖x‖ := by rw [← hxu]
  let raw : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ :=
    WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u.1) (quatInner x u.1))
  have hpos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hraw_sq : ‖raw‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp only [raw, Fin.snoc_castSucc, Fin.snoc_last, hqnorm]
    rw [← PiLp.norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.1 u.2, one_pow]
  have hraw : ‖raw‖ = Real.sqrt (1 + ‖x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg raw), hraw_sq]
  change ‖(Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • raw‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), hraw, inv_mul_cancel₀ hpos.ne']

/-- **Right `S³`-equivariance** of `thomSphereLift`. -/
@[simp, grind =]
theorem thomSphereLift_op_smul (q : sphere (0 : ℍ) 1)
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    thomSphereLift (u <• q) x = thomSphereLift u x <• (q : ℍ) := by
  refine PiLp.ext fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [thomSphereLift, Sphere.coe_op_sphere_smul, Algebra.smul_mul_assoc]

/-- Normalizing `thomSphereLift u x` to `S⁴ⁿ⁺⁷` and projecting to `HPⁿ⁺¹` is invariant under right
`S³`-scaling of `u`. -/
theorem mk_normalize_thomSphereLift_op_smul (q : sphere (0 : ℍ) 1)
    (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) :
    mk (n + 1) ⟨NormedSpace.normalize (thomSphereLift (u <• q) x),
      mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize (thomSphereLift_ne_zero (u <• q) x))⟩ =
    mk (n + 1) ⟨NormedSpace.normalize (thomSphereLift u x),
      mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize (thomSphereLift_ne_zero u x))⟩ := by
  simpa only [thomSphereLift_op_smul] using
    mk_normalize_op_smul (n + 1) (thomSphereLift_ne_zero u x) (ne_zero_of_mem_unit_sphere q)

variable (n) in
/-- The **Atiyah–James open Thom map** `αₙ : E(γ_ℍⁿ) → HPⁿ⁺¹` descending `thomSphereLift` to the
total space of the tautological bundle. -/
def thomOpenMap (z : tautologicalTotalSpace n) : QuaternionicProjectiveSpace (n + 1) :=
  QuaternionicProjectiveSpace.lift n
    (fun u ↦ mk (n + 1) ⟨NormedSpace.normalize (thomSphereLift u z.1.2),
      mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize (thomSphereLift_ne_zero u z.1.2))⟩)
    (fun q u ↦ mk_normalize_thomSphereLift_op_smul q u z.1.2)
    z.1.1

/-- Unfolding formula for `thomOpenMap`. -/
theorem thomOpenMap_def (z : tautologicalTotalSpace n) :
    thomOpenMap n z =
      QuaternionicProjectiveSpace.lift n
        (fun u ↦ mk (n + 1) ⟨NormedSpace.normalize (thomSphereLift u z.1.2),
          mem_sphere_zero_iff_norm.2
            (NormedSpace.norm_normalize (thomSphereLift_ne_zero u z.1.2))⟩)
        (fun q u ↦ mk_normalize_thomSphereLift_op_smul q u z.1.2)
        z.1.1 := by
  rfl

/-- Evaluating `thomOpenMap n` on `⟨(mk n u, x), hx⟩` projects `thomSphereLift u x` to `HPⁿ⁺¹`. -/
@[simp, grind =]
theorem thomOpenMap_mk {u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1}
    {x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ} (hx : (mk n u, x) ∈ tautologicalTotalSpace n) :
    thomOpenMap n ⟨(mk n u, x), hx⟩ =
      mk (n + 1) ⟨thomSphereLift u x,
        mem_sphere_zero_iff_norm.2 (norm_thomSphereLift_eq_one hx)⟩ := by
  rw [thomOpenMap_def, QuaternionicProjectiveSpace.lift_mk]
  exact congrArg (mk (n + 1)) (Subtype.ext
    (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_thomSphereLift_eq_one hx)))

/-- Along `tautologicalZeroSection n`, `thomOpenMap n` sends `[u]` to `[(u, 0)]`. -/
@[grind =]
theorem thomOpenMap_zeroSection_mk (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    thomOpenMap n (tautologicalZeroSection n (mk n u)) =
      mk (n + 1) ⟨WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u.1) 0), by
        rw [mem_sphere_zero_iff_norm]
        have h := norm_thomSphereLift_eq_one (zero_mem_tautologicalTotalSpace (mk n u))
        rwa [thomSphereLift_zero] at h⟩ := by
  have h0 : tautologicalZeroSection n (mk n u) =
      ⟨(mk n u, 0), zero_mem_tautologicalTotalSpace (mk n u)⟩ :=
    Subtype.ext (coe_tautologicalZeroSection_apply (mk n u))
  rw [h0, thomOpenMap_mk]
  exact congrArg (mk (n + 1)) (Subtype.ext (thomSphereLift_zero u))

/-- Along the zero section `tautologicalZeroSection n`, `thomOpenMap n` coincides with the standard
coordinate hyperplane inclusion `hyperplaneInclusion n` ($\alpha_n(\sigma_0(p)) = \iota_n(p)$). -/
@[simp, grind =]
theorem thomOpenMap_tautologicalZeroSection (p : QuaternionicProjectiveSpace n) :
    thomOpenMap n (tautologicalZeroSection n p) = hyperplaneInclusion n p := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    rw [thomOpenMap_zeroSection_mk, hyperplaneInclusion_mk]
    refine congrArg (mk (n + 1)) (Subtype.ext (PiLp.ext fun i ↦ ?_))
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [PiLp.toLp_apply, Fin.snoc_last, LinearIsometry.coe_unitSphereMap_apply,
        flagLinearIsometry_apply_of_gt (Nat.le_succ n) u.1 (by simp)]
    · rw [PiLp.toLp_apply, Fin.snoc_castSucc, LinearIsometry.coe_unitSphereMap_apply,
        flagLinearIsometry_apply_of_lt (Nat.le_succ n) u.1 j.is_lt]
      rfl

/-- Composing `thomOpenMap n` with `tautologicalZeroSection n` recovers `hyperplaneInclusion n`
($\alpha_n \circ \sigma_0 = \iota_n$). -/
@[simp]
theorem thomOpenMap_comp_tautologicalZeroSection :
    thomOpenMap n ∘ tautologicalZeroSection n = hyperplaneInclusion n :=
  funext thomOpenMap_tautologicalZeroSection

/-- Continuity of `thomOpenMap n`. -/
@[fun_prop]
theorem continuous_thomOpenMap : Continuous (thomOpenMap n) := by
  let amb : QuaternionicProjectiveSpace n × (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) →
      QuaternionicProjectiveSpace (n + 1) :=
    fun px ↦ QuaternionicProjectiveSpace.lift n
      (fun u ↦ mk (n + 1) ⟨NormedSpace.normalize (thomSphereLift u px.2),
        mem_sphere_zero_iff_norm.2
          (NormedSpace.norm_normalize (thomSphereLift_ne_zero u px.2))⟩)
      (fun q u ↦ mk_normalize_thomSphereLift_op_smul q u px.2)
      px.1
  have hamb : Continuous amb := by
    have hq := ((isOpenQuotientMap_mk n).prodMap
      (IsOpenQuotientMap.id (X := PiLp 2 fun _ : Fin (n + 1) ↦ ℍ))).isQuotientMap
    rw [hq.continuous_iff]
    have hlift_cont : Continuous fun ux : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ×
        (PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) ↦ thomSphereLift ux.1 ux.2 := by
      refine (((continuous_const.add (continuous_snd.norm.pow 2)).sqrt).inv₀ fun ux ↦
        (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ux.2‖))).ne').smul ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact continuous_quatInner.comp
          (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      · simp only [Fin.snoc_castSucc]
        exact (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_fst)
    refine ((continuous_mk_normalize (n + 1)).comp
      (hlift_cont.subtype_mk fun ux ↦ thomSphereLift_ne_zero ux.1 ux.2)).congr fun ux ↦ ?_
    dsimp only [Function.comp_apply, Prod.map, id_eq, amb]
    rw [QuaternionicProjectiveSpace.lift_mk]
  exact hamb.comp continuous_subtype_val

private def initLp (w : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ :=
  WithLp.toLp 2 fun j ↦ w j.castSucc

private lemma continuous_initLp : Continuous (initLp (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.castSucc)

private lemma initLp_op_smul (w : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) (q : ℍ) :
    initLp (w <• q) = initLp w <• q :=
  PiLp.ext fun _ ↦ rfl

private lemma norm_sq_initLp_add_last (w : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) :
    ‖initLp w‖ ^ 2 + ‖w (Fin.last (n + 1))‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  symm
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma mk_ne_lastSingle_iff (w : sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1) :
    mk (n + 1) w ≠ mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩ ↔
      initLp w.1 ≠ 0 := by
  refine not_iff_not.2 ⟨?_, fun h0 ↦ ?_⟩
  · rw [mk_eq_mk_iff]
    rintro ⟨q, rfl⟩
    refine PiLp.ext fun j ↦ ?_
    simp [initLp, Sphere.coe_op_sphere_smul]
  · have hlast_norm : ‖w.1 (Fin.last (n + 1))‖ = 1 := by
      have hsq := norm_sq_initLp_add_last w.1
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_add,
        mem_sphere_zero_iff_norm.1 w.2, one_pow] at hsq
      nlinarith [norm_nonneg (w.1 (Fin.last (n + 1)))]
    refine (mk_eq_mk_iff (n + 1) w _).2
      ⟨⟨w.1 (Fin.last (n + 1)), mem_sphere_zero_iff_norm.2 hlast_norm⟩, Subtype.ext ?_⟩
    refine PiLp.ext fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Sphere.coe_op_sphere_smul]
    · have hj : w.1 j.castSucc = 0 :=
        congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ ↦ v j) h0
      simp [Sphere.coe_op_sphere_smul, hj]

private lemma thomOpenMap_ne_lastSingle (z : tautologicalTotalSpace n) :
    thomOpenMap n z ≠ mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩ := by
  rcases z with ⟨⟨p, x⟩, hx⟩
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    rw [thomOpenMap_mk hx, mk_ne_lastSingle_iff]
    have hinit : initLp (thomSphereLift u x) = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • u.1 :=
      PiLp.ext fun j ↦ thomSphereLift_castSucc u x j
    rw [hinit]
    exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
      (ne_zero_of_mem_unit_sphere u)

private lemma thomInvVec_mem_tautologicalTotalSpace
    {w : sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1} (hw : initLp w.1 ≠ 0) :
    (mk n ⟨NormedSpace.normalize (initLp w.1),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩,
      (‖initLp w.1‖ ^ 2)⁻¹ • (initLp w.1 <• star (w.1 (Fin.last (n + 1))))) ∈
      tautologicalTotalSpace n := by
  have hni : ‖initLp w.1‖ ≠ 0 := norm_ne_zero_iff.2 hw
  refine (mk_mem_tautologicalTotalSpace_iff_exists_smul _ _).2
    ⟨‖initLp w.1‖⁻¹ • star (w.1 (Fin.last (n + 1))), PiLp.ext fun j ↦ ?_⟩
  have hnorm_j : ‖initLp w.1‖ • NormedSpace.normalize (initLp w.1) j = initLp w.1 j :=
    congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ ↦ v j)
      (NormedSpace.norm_smul_normalize (initLp w.1))
  have hj : NormedSpace.normalize (initLp w.1) j = ‖initLp w.1‖⁻¹ • initLp w.1 j :=
    (inv_smul_eq_iff₀ hni).2 hnorm_j.symm
  change (‖initLp w.1‖ ^ 2)⁻¹ • (initLp w.1 j * star (w.1 (Fin.last (n + 1)))) =
    NormedSpace.normalize (initLp w.1) j * (‖initLp w.1‖⁻¹ • star (w.1 (Fin.last (n + 1))))
  rw [hj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq, inv_pow]

private def thomOpenInvSphere (w : sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1) :
    tautologicalTotalSpace n := by
  classical
  exact if hw : initLp w.1 = 0 then
    tautologicalZeroSection n (basePoint n)
  else
    ⟨(mk n ⟨NormedSpace.normalize (initLp w.1),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩,
      (‖initLp w.1‖ ^ 2)⁻¹ • (initLp w.1 <• star (w.1 (Fin.last (n + 1))))),
      thomInvVec_mem_tautologicalTotalSpace hw⟩

private lemma thomOpenInvSphere_of_eq_zero
    {w : sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1} (hw : initLp w.1 = 0) :
    thomOpenInvSphere w = tautologicalZeroSection n (basePoint n) := by
  classical
  rw [thomOpenInvSphere, dite_eq_left_of_eq_true (eq_true hw)]

private lemma thomOpenInvSphere_of_ne_zero
    {w : sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1} (hw : initLp w.1 ≠ 0) :
    thomOpenInvSphere w =
      ⟨(mk n ⟨NormedSpace.normalize (initLp w.1),
          mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩,
        (‖initLp w.1‖ ^ 2)⁻¹ • (initLp w.1 <• star (w.1 (Fin.last (n + 1))))),
        thomInvVec_mem_tautologicalTotalSpace hw⟩ := by
  classical
  rw [thomOpenInvSphere, dite_eq_right_of_eq_false (eq_false hw)]

private lemma thomOpenInvSphere_op_smul (q : sphere (0 : ℍ) 1)
    (w : sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1) :
    thomOpenInvSphere (w <• q) = thomOpenInvSphere w := by
  have hinit : initLp (w <• q).1 = initLp w.1 <• (q : ℍ) := initLp_op_smul w.1 (q : ℍ)
  have hnorm : ‖initLp (w <• q).1‖ = ‖initLp w.1‖ := by
    rw [hinit, norm_smul, norm_op, mem_sphere_zero_iff_norm.1 q.2, one_mul]
  have hzero_iff : initLp (w <• q).1 = 0 ↔ initLp w.1 = 0 := by
    rw [← norm_eq_zero, hnorm, norm_eq_zero]
  by_cases hw : initLp w.1 = 0
  · rw [thomOpenInvSphere_of_eq_zero (hzero_iff.2 hw), thomOpenInvSphere_of_eq_zero hw]
  · have hwq : initLp (w <• q).1 ≠ 0 := mt hzero_iff.1 hw
    rw [thomOpenInvSphere_of_ne_zero hwq, thomOpenInvSphere_of_ne_zero hw]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only
      simpa only [hinit] using
        mk_normalize_op_smul n hw (ne_zero_of_mem_unit_sphere q)
    · dsimp only
      have hqstar : (q : ℍ) * star (q : ℍ) = 1 := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
          mem_sphere_zero_iff_norm.1 q.2, mul_one, Quaternion.coe_one]
      rw [hnorm]
      refine congrArg ((‖initLp w.1‖ ^ 2)⁻¹ • ·) (PiLp.ext fun j ↦ ?_)
      simp only [initLp_op_smul, Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul,
        unop_op, star_mul]
      calc
        initLp w.1 j * (q : ℍ) * (star (q : ℍ) * star (w.1 (Fin.last (n + 1))))
            = initLp w.1 j * ((q : ℍ) * star (q : ℍ)) * star (w.1 (Fin.last (n + 1))) := by
              simp [mul_assoc]
        _ = initLp w.1 j * star (w.1 (Fin.last (n + 1))) := by rw [hqstar, mul_one]

private def thomOpenInvAmb (y : QuaternionicProjectiveSpace (n + 1)) : tautologicalTotalSpace n :=
  QuaternionicProjectiveSpace.lift (n + 1) thomOpenInvSphere thomOpenInvSphere_op_smul y

private lemma continuousOn_thomOpenInvAmb :
    ContinuousOn (thomOpenInvAmb (n := n))
      ({mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩}ᶜ) := by
  let W : Set (sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1) := {v | initLp v.1 ≠ 0}
  have hW_open : IsOpen W :=
    isOpen_ne_fun (continuous_initLp.comp continuous_subtype_val) continuous_const
  have hW_cont : ContinuousOn (thomOpenInvSphere (n := n)) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hinit_cont : Continuous fun v : W ↦ initLp v.1.1 :=
      continuous_initLp.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hvec_cont : Continuous fun v : W ↦
        (‖initLp v.1.1‖ ^ 2)⁻¹ • (initLp v.1.1 <• star (v.1.1 (Fin.last (n + 1)))) := by
      refine ((hinit_cont.norm.pow 2).inv₀ fun v ↦
        pow_ne_zero 2 (norm_ne_zero_iff.2 v.2)).smul ?_
      exact (continuous_op.comp (((PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp
        (continuous_subtype_val.comp continuous_subtype_val)).star)).smul hinit_cont
    have hclean : Continuous fun v : W ↦
        (⟨(mk n ⟨NormedSpace.normalize (initLp v.1.1),
            mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize v.2)⟩,
          (‖initLp v.1.1‖ ^ 2)⁻¹ • (initLp v.1.1 <• star (v.1.1 (Fin.last (n + 1))))),
          thomInvVec_mem_tautologicalTotalSpace v.2⟩ : tautologicalTotalSpace n) :=
      (((continuous_mk_normalize n).comp (hinit_cont.subtype_mk Subtype.prop)).prodMk
        hvec_cont).subtype_mk _
    exact hclean.congr fun v ↦ (thomOpenInvSphere_of_ne_zero v.2).symm
  intro y hy
  obtain ⟨w, rfl⟩ := mk_surjective (n + 1) y
  have hw : initLp w.1 ≠ 0 := (mk_ne_lastSingle_iff w).1 (mem_compl_singleton_iff.1 hy)
  exact (continuousAt_lift (n + 1) thomOpenInvSphere_op_smul
    (hW_cont.continuousAt (hW_open.mem_nhds hw))).continuousWithinAt

private lemma thomOpenInvAmb_thomOpenMap (z : tautologicalTotalSpace n) :
    thomOpenInvAmb (thomOpenMap n z) = z := by
  rcases z with ⟨⟨p, x⟩, hx⟩
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h u =>
    have hxu : x = u.1 <• quatInner u.1 x :=
      (mk_mem_tautologicalTotalSpace_iff_eq_smul_quatInner u x).1 hx
    set r : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹
    have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    let w : sphere (0 : PiLp 2 fun _ : Fin (n + 2) ↦ ℍ) 1 :=
      ⟨thomSphereLift u x, mem_sphere_zero_iff_norm.2 (norm_thomSphereLift_eq_one hx)⟩
    have hinit : initLp w.1 = r • u.1 := PiLp.ext fun j ↦ thomSphereLift_castSucc u x j
    have hw_ne : initLp w.1 ≠ 0 := by
      rw [hinit]
      exact smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u)
    have hnorm_init : ‖initLp w.1‖ = r := by
      rw [hinit, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 u.2, mul_one]
    have hnorm_u : NormedSpace.normalize (initLp w.1) = u.1 := by
      rw [hinit, NormedSpace.normalize_smul_of_pos hr,
        NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 u.2)]
    rw [thomOpenMap_mk hx, thomOpenInvAmb, QuaternionicProjectiveSpace.lift_mk,
      thomOpenInvSphere_of_ne_zero hw_ne]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (mk n) (Subtype.ext hnorm_u)
    · dsimp only
      rw [hnorm_init, hinit]
      have hlast : star (w.1 (Fin.last (n + 1))) = r • quatInner u.1 x := by
        change star (thomSphereLift u x (Fin.last (n + 1))) = r • quatInner u.1 x
        rw [thomSphereLift_last, QuaternionAlgebra.star_smul, star_quatInner]
      rw [hlast]
      refine (PiLp.ext fun j ↦ ?_).trans hxu.symm
      change (r ^ 2)⁻¹ • ((r • u.1 j) * (r • quatInner u.1 x)) = u.1 j * quatInner u.1 x
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_assoc,
        ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]

private lemma thomOpenMap_thomOpenInvAmb {y : QuaternionicProjectiveSpace (n + 1)}
    (hy : y ≠ mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩) :
    thomOpenMap n (thomOpenInvAmb y) = y := by
  induction y using QuaternionicProjectiveSpace.inductionOn with
  | h w =>
    have hw : initLp w.1 ≠ 0 := (mk_ne_lastSingle_iff w).1 hy
    set s : ℝ := ‖initLp w.1‖
    have hs : 0 < s := norm_pos_iff.2 hw
    let u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
      ⟨NormedSpace.normalize (initLp w.1),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩
    have hu_smul : s • u.1 = initLp w.1 := NormedSpace.norm_smul_normalize (initLp w.1)
    have hu_eq : u.1 = s⁻¹ • initLp w.1 := (inv_smul_eq_iff₀ hs.ne').2 hu_smul.symm
    let a : ℍ := w.1 (Fin.last (n + 1))
    let x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ := (s ^ 2)⁻¹ • (initLp w.1 <• star a)
    have hx_eq : x = u.1 <• (s⁻¹ • star a) := by
      refine PiLp.ext fun j ↦ ?_
      change (s ^ 2)⁻¹ • (initLp w.1 j * star a) = u.1 j * (s⁻¹ • star a)
      rw [hu_eq, PiLp.smul_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        ← sq, inv_pow]
    have hnorm_sq_w : s ^ 2 + ‖a‖ ^ 2 = 1 := by
      simpa [s, a, mem_sphere_zero_iff_norm.1 w.2] using norm_sq_initLp_add_last w.1
    have h1x : 1 + ‖x‖ ^ 2 = (s⁻¹) ^ 2 := by
      have hnx : ‖x‖ = s⁻¹ * ‖a‖ := by
        rw [hx_eq, norm_smul, norm_op, mem_sphere_zero_iff_norm.1 u.2, mul_one, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hs.le), norm_star]
      rw [hnx, mul_pow]
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      calc
        1 + s⁻¹ ^ 2 * ‖a‖ ^ 2 = (s ^ 2 + ‖a‖ ^ 2) / s ^ 2 := by field_simp [hs2]
        _ = 1 / s ^ 2 := by rw [hnorm_sq_w]
        _ = (s⁻¹) ^ 2 := by rw [one_div, inv_pow]
    have hsqrt_inv : (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ = s := by
      rw [h1x, Real.sqrt_sq (inv_nonneg.2 hs.le), inv_inv]
    have hqin : quatInner x u.1 = s⁻¹ • a := by
      rw [hx_eq, quatInner_op_smul_left, quatInner_self, mem_sphere_zero_iff_norm.1 u.2, one_pow,
        Quaternion.coe_one, mul_one, QuaternionAlgebra.star_smul, star_star]
    rw [thomOpenInvAmb, QuaternionicProjectiveSpace.lift_mk, thomOpenInvSphere_of_ne_zero hw,
      thomOpenMap_mk]
    refine congrArg (mk (n + 1)) (Subtype.ext (PiLp.ext fun i ↦ ?_))
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change thomSphereLift u x (Fin.last (n + 1)) = a
      rw [thomSphereLift_last, hsqrt_inv, hqin, smul_inv_smul₀ hs.ne']
    · change thomSphereLift u x j.castSucc = w.1 j.castSucc
      rw [thomSphereLift_castSucc, hsqrt_inv, hu_eq, PiLp.smul_apply, smul_inv_smul₀ hs.ne']
      rfl

variable (n) in
/-- **Punctured projective homeomorphism** `E(γ_ℍⁿ) ≃ₜ HPⁿ⁺¹ \ {[eₙ₊₁]}` induced by `thomOpenMap n`
and the explicit projection-truncation inverse `ρ`. -/
def thomOpenHomeomorph :
    tautologicalTotalSpace n ≃ₜ
      ({mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩}ᶜ :
        Set (QuaternionicProjectiveSpace (n + 1))) where
  toFun z := ⟨thomOpenMap n z, mem_compl_singleton_iff.2 (thomOpenMap_ne_lastSingle z)⟩
  invFun y := thomOpenInvAmb y.1
  left_inv := thomOpenInvAmb_thomOpenMap
  right_inv y := Subtype.ext (thomOpenMap_thomOpenInvAmb (mem_compl_singleton_iff.1 y.2))
  continuous_toFun := continuous_thomOpenMap.subtype_mk _
  continuous_invFun := continuousOn_thomOpenInvAmb.comp_continuous continuous_subtype_val
    Subtype.prop

/-- Coercing `thomOpenHomeomorph n z` to `HPⁿ⁺¹` recovers `thomOpenMap n z`. -/
@[grind =]
theorem coe_thomOpenHomeomorph_apply (z : tautologicalTotalSpace n) :
    (thomOpenHomeomorph n z : QuaternionicProjectiveSpace (n + 1)) = thomOpenMap n z := by
  rfl

/-- `thomOpenMap n` is injective. -/
theorem thomOpenMap_injective : Function.Injective (thomOpenMap n) := by
  intro z₁ z₂ h
  exact (thomOpenHomeomorph n).injective (Subtype.ext h : thomOpenHomeomorph n z₁ =
    thomOpenHomeomorph n z₂)

/-- **Exact image of `thomOpenMap n`**: `thomOpenMap n` maps `tautologicalTotalSpace n` onto the
complement of the north-pole line `[eₙ₊₁]` in `QuaternionicProjectiveSpace (n + 1)`. -/
theorem range_thomOpenMap :
    Set.range (thomOpenMap n) =
      {mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩}ᶜ := by
  refine Subset.antisymm ?_ fun y hy ↦ ⟨(thomOpenHomeomorph n).symm ⟨y, hy⟩,
    congrArg Subtype.val ((thomOpenHomeomorph n).apply_symm_apply ⟨y, hy⟩)⟩
  rintro _ ⟨z, rfl⟩
  exact mem_compl_singleton_iff.2 (thomOpenMap_ne_lastSingle z)

/-- **Open embedding theorem**: `thomOpenMap n` is an open topological embedding of
`tautologicalTotalSpace n` into `QuaternionicProjectiveSpace (n + 1)`. -/
theorem isOpenEmbedding_thomOpenMap : IsOpenEmbedding (thomOpenMap n) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp (thomOpenHomeomorph n).isOpenEmbedding

variable (n) in
/-- **Atiyah–James Thom space homeomorphism**: extending `thomOpenMap n` by sending the Alexandroff
point at infinity `∞` to `[eₙ₊₁]` identifies the Thom space `OnePoint (tautologicalTotalSpace n)`
canonically and homeomorphically with `QuaternionicProjectiveSpace (n + 1)`. -/
def thomSpaceHomeomorph :
    OnePoint (tautologicalTotalSpace n) ≃ₜ QuaternionicProjectiveSpace (n + 1) :=
  OnePoint.equivOfIsEmbeddingOfRangeEq
    (mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩)
    (thomOpenMap n)
    (isOpenEmbedding_thomOpenMap (n := n)).isEmbedding
    (range_thomOpenMap (n := n))

/-- Unfolding formula for `thomSpaceHomeomorph`. -/
theorem thomSpaceHomeomorph_def (n : ℕ) :
    thomSpaceHomeomorph n =
      OnePoint.equivOfIsEmbeddingOfRangeEq
        (mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩)
        (thomOpenMap n)
        (isOpenEmbedding_thomOpenMap (n := n)).isEmbedding
        (range_thomOpenMap (n := n)) := by
  rfl

/-- On finite points of `tautologicalTotalSpace n`, `thomSpaceHomeomorph n` agrees with
`thomOpenMap n`. -/
@[simp, grind =]
theorem thomSpaceHomeomorph_coe (x : tautologicalTotalSpace n) :
    thomSpaceHomeomorph n x = thomOpenMap n x := by
  rfl

/-- At the Alexandroff point `∞`, `thomSpaceHomeomorph n` evaluates to `[eₙ₊₁]`. -/
@[simp, grind =]
theorem thomSpaceHomeomorph_infty :
    thomSpaceHomeomorph n ∞ =
      mk (n + 1) ⟨WithLp.toLp 2 (Pi.single (Fin.last (n + 1)) 1), by simp⟩ := by
  rfl

end ThomSpace

end QuaternionicProjectiveSpace

end TauCeti
