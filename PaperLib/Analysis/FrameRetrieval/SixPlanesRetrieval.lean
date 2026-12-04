module

public import PaperLib.Analysis.FrameRetrieval.SubspacePhaseRetrieval

/-!
# Six 2-Planes in `ℝ⁴` Performing Subspace Phase Retrieval

General projection-energy criterion for subspace phase retrieval, explicit inner-product
formula for orthogonal projection onto a two-dimensional span of orthogonal vectors,
and an exact integer sum-of-squares certificate showing that six explicit 2-planes in
`EuclideanSpace ℝ (Fin 4)` perform subspace phase retrieval (a construction due to Wang–Xu).

## Main declarations

- `InnerProductSpace.doesSubspacePhaseRetrieval_of_sum_sq_inner_starProjection_ge`
- `InnerProductSpace.starProjection_span_pair_inner`
- `InnerProductSpace.finFourSixPlaneSubspaces`
- `InnerProductSpace.finFourSixPlaneSubspaces_def`
- `InnerProductSpace.finrank_finFourSixPlaneSubspaces`
- `InnerProductSpace.doesSubspacePhaseRetrieval_finFourSixPlaneSubspaces`
- `InnerProductSpace.exists_six_twoDim_subspace_phaseRetrieval_finFour`
-/

public section

open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### General projection-energy and two-plane projection helpers -/

/-- A family of subspaces in a finite-dimensional real inner product space performs subspace
phase retrieval whenever the squared projection-inner-product energy is bounded below by
`c * ‖x‖ ^ 2 * ‖y‖ ^ 2` with `0 < c`. -/
theorem doesSubspacePhaseRetrieval_of_sum_sq_inner_starProjection_ge {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype I]
    (W : I → Submodule ℝ H) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x y : H, c * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤
      ∑ i : I, ⟪(W i).starProjection x, y⟫_ℝ ^ 2) :
    DoesSubspacePhaseRetrieval ℝ W := by
  rw [doesSubspacePhaseRetrieval_iff_span_starProjection]
  intro x hx
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  have hzero : ∀ i : I, ⟪(W i).starProjection x, y⟫_ℝ = 0 := fun i ↦
    (Submodule.mem_orthogonal _ y).mp hy _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle : c * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ 0 := by
    simpa [hzero] using hbound x y
  have hcx : 0 < c * ‖x‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hy2 : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hcx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy2 (sq_nonneg _)))

/-- For orthogonal nonzero vectors `u` and `v`, `Submodule.span ℝ {u, v}` has dimension `2`
and its orthogonal projection satisfies an explicit rank-two inner-product formula. -/
theorem starProjection_span_pair_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} [(Submodule.span ℝ {u, v}).HasOrthogonalProjection]
    (huv : ⟪u, v⟫_ℝ = 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 ∧
      ∀ x y : E, ⟪(Submodule.span ℝ {u, v}).starProjection x, y⟫_ℝ =
        (⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ) / ‖u‖ ^ 2 + (⟪v, x⟫_ℝ * ⟪v, y⟫_ℝ) / ‖v‖ ^ 2 := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    fin_cases i
    · have h1 := congrArg (⟪·, u⟫_ℝ) hsum
      rw [inner_add_left, inner_smul_left, inner_smul_left, hvu,
        real_inner_self_eq_norm_sq, inner_zero_left] at h1
      simpa [hu] using h1
    · have h1 := congrArg (⟪·, v⟫_ℝ) hsum
      rw [inner_add_left, inner_smul_left, inner_smul_left, huv,
        real_inner_self_eq_norm_sq, inner_zero_left] at h1
      simpa [hv] using h1
  have hrange : Set.range ![u, v] = ({u, v} : Set E) := by
    ext w; simp; tauto
  have hdim : Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hdim, fun x y ↦ ?_⟩
  let p : E := (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u + (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  have hpmem : p ∈ Submodule.span ℝ {u, v} :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hproj : (Submodule.span ℝ {u, v}).starProjection x = p := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpmem fun w hw ↦ ?_
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [inner_add_right, ha, hb, add_zero]) (fun r _ _ ha ↦ by
      rw [inner_smul_right, ha, mul_zero]) hw
    rintro w (hw | hw) <;> rw [hw]
    · simp only [p, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, hvu, mul_zero, add_zero]
      rw [real_inner_comm x u, div_mul_cancel₀ _ hu2, sub_self]
    · simp only [p, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, huv, mul_zero, zero_add]
      rw [real_inner_comm x v, div_mul_cancel₀ _ hv2, sub_self]
  rw [hproj]
  simp only [p, inner_add_left, inner_smul_left, conj_trivial]
  ring

/-! ### Explicit six 2-planes in `ℝ⁴` -/

/-- Explicit family of six 2-dimensional subspaces of `ℝ⁴` performing subspace phase
retrieval. -/
def finFourSixPlaneSubspaces : Fin 6 → Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  ![Submodule.span ℝ {WithLp.toLp 2 ![2, 1, 2, 0], WithLp.toLp 2 ![0, 2, -1, -1]},
    Submodule.span ℝ {WithLp.toLp 2 ![1, 0, -1, 0], WithLp.toLp 2 ![0, 1, 0, 0]},
    Submodule.span ℝ {WithLp.toLp 2 ![2, 1, -2, 1], WithLp.toLp 2 ![7, -4, 3, -4]},
    Submodule.span ℝ {WithLp.toLp 2 ![2, 0, -1, -2], WithLp.toLp 2 ![2, -3, 2, 1]},
    Submodule.span ℝ {WithLp.toLp 2 ![1, 1, 1, 1], WithLp.toLp 2 ![1, -5, 3, 1]},
    Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0, 1], WithLp.toLp 2 ![0, 1, 0, 0]}]

/-- Definitional equation for `InnerProductSpace.finFourSixPlaneSubspaces`. -/
theorem finFourSixPlaneSubspaces_def : finFourSixPlaneSubspaces =
    ![Submodule.span ℝ {WithLp.toLp 2 ![2, 1, 2, 0], WithLp.toLp 2 ![0, 2, -1, -1]},
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0, -1, 0], WithLp.toLp 2 ![0, 1, 0, 0]},
      Submodule.span ℝ {WithLp.toLp 2 ![2, 1, -2, 1], WithLp.toLp 2 ![7, -4, 3, -4]},
      Submodule.span ℝ {WithLp.toLp 2 ![2, 0, -1, -2], WithLp.toLp 2 ![2, -3, 2, 1]},
      Submodule.span ℝ {WithLp.toLp 2 ![1, 1, 1, 1], WithLp.toLp 2 ![1, -5, 3, 1]},
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0, 1], WithLp.toLp 2 ![0, 1, 0, 0]}] := by rfl

private def pairU : Fin 6 → EuclideanSpace ℝ (Fin 4) :=
  ![WithLp.toLp 2 ![2, 1, 2, 0], WithLp.toLp 2 ![1, 0, -1, 0], WithLp.toLp 2 ![2, 1, -2, 1],
    WithLp.toLp 2 ![2, 0, -1, -2], WithLp.toLp 2 ![1, 1, 1, 1], WithLp.toLp 2 ![1, 0, 0, 1]]

private def pairV : Fin 6 → EuclideanSpace ℝ (Fin 4) :=
  ![WithLp.toLp 2 ![0, 2, -1, -1], WithLp.toLp 2 ![0, 1, 0, 0], WithLp.toLp 2 ![7, -4, 3, -4],
    WithLp.toLp 2 ![2, -3, 2, 1], WithLp.toLp 2 ![1, -5, 3, 1], WithLp.toLp 2 ![0, 1, 0, 0]]

private lemma finFourSixPlaneSubspaces_eq_span_pair (i : Fin 6) :
    finFourSixPlaneSubspaces i = Submodule.span ℝ {pairU i, pairV i} := by
  fin_cases i <;> rfl

private lemma pair_orth (i : Fin 6) : ⟪pairU i, pairV i⟫_ℝ = 0 := by
  fin_cases i <;>
    simp [pairU, pairV, PiLp.inner_apply, Fin.sum_univ_four] <;> norm_num

private lemma pairU_ne_zero (i : Fin 6) : pairU i ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
  fin_cases i <;> simp [pairU] at h0

private lemma pairV_ne_zero (i : Fin 6) : pairV i ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h
  fin_cases i <;> simp [pairV] at h1

/-- Each subspace in `InnerProductSpace.finFourSixPlaneSubspaces` has dimension `2`. -/
theorem finrank_finFourSixPlaneSubspaces (i : Fin 6) :
    Module.finrank ℝ (finFourSixPlaneSubspaces i) = 2 := by
  rw [finFourSixPlaneSubspaces_eq_span_pair]
  exact (starProjection_span_pair_inner (pair_orth i) (pairU_ne_zero i) (pairV_ne_zero i)).1

/-! ### Verified integer SOS certificate -/

private def h70 (hi lo : Int) : Int := hi * (10 : Int) ^ 70 + lo

private def sosFactor : Int :=
  h70 (h70 11
    4754112741819272984292397056163141378816717453737667065971676625488741)
    5790896200881471731016438459859826898615561713808581305045739382698500

private def sosS : List Int :=
  [ h70 84440112392802997045101101586580677982940925278688496737286001931926
      9621626855188286586998540425651110983737023960054310950187671625741500,
    h70 627970939596199732607749983910911225842716880070564806732502896
      1583085722134794840936950124868372075342905120469713712199830347463100,
    h70 22696550185867113635895816120503893154490797700131626156581
      4931541846649694445088486481036030900090404321867755580005905685845100,
    h70 36478098660783769284678457046139664256963431006079326615
      5423846272021388261951247608640524300230584626998533597931108705419500,
    h70 972813717254807297727325471918821607961304723796587196
      4792218373664224342226741792586000351448136850462015512514568182491075,
    h70 179626391642302293185725380255717565384494349684352818
      9504099015293487021826220475306408105305966146441057666979505853727300,
    h70 244915063412037099451281589566754963140827604607186
      2823526269540552914091189094214889965326645762692376604408776416927125,
    h70 62393039926980810510829079297611046639536956841781
      7546550198959849168747459951683783120417346336285386282370170715948900,
    h70 60771037796648368693284000236196605055247263281217
      9655420399893839612941838112447664107166755391224883617282925201322460,
    h70 213425279128592896429402979840377424908069826306236
      4946513389731206771402655865139277821377973218031879802797958751333100,
    h70 6392953048450483105651354536396098543342482348486
      8684152404370862708789544096897222191232276623353439894811562704921044,
    h70 24356649878858029785298891202316204898444042297
      5330885362511725523751424341051073031893508973152509509649337809682309,
    h70 4550554493398098318035047381167807013669109416
      1557456686388824925578049595849625934207247131215107189483572719690375,
    h70 3279962187632615707450109049419225293109975646
      7176860300673118561167434841274967142528348642030983228973983646434250,
    h70 1183634381106470461824585768885627803182957044
      9092712500424663106334424175380591551371564357006259119935533141188650,
    h70 4698991964847644285838448048906846053818857100115977955159898110820840
      1053515152661280339516554993637398756831637204697928389964738846152400 ]

private def sosB : List (List Int) :=
  [ [1359, -128, -76, 0, -128, 1446, -392, 31, -76, -392, 959, 93, 0, 31, 93, 691],
    [0, 134465, 126172, 135900, 122234, 255756, 17774, -4186, 101710, 42236, 95572, 24135,
      123669, -28648, 36366, 10985],
    [0, 0, 37600979, -2935720, -1284822, -500508, -8900792, -9463127, 30190595, -6331148,
      7481984, 15804585, -7851097, -13242956, 18299592, 9823810],
    [0, 0, 0, 752973033, -2715503, 658045252, 86121045, 140453932, -129976823, 91552051,
      -241195293, 13485592, 628647433, 94486227, 131939752, 340642624],
    [0, 0, 0, 0, 1409943340, 1469057032, 1422461529, -1720433150, 2707976035, -644452118,
      676832307, 1225109218, 1323973729, 1070796993, -150746579, 294972469],
    [0, 0, 0, 0, 0, 16311689803, 1159598176, -5483777770, 703678275, 792333918, 2726334243,
      5904292962, 1024152246, -5142393688, 4944164444, 1818547101],
    [0, 0, 0, 0, 0, 0, 64630323023, 54696795726, -36538129831, 3637133430, -29075498887,
      -91044470686, -28160706801, 45309893459, -23668636141, -11893269257],
    [0, 0, 0, 0, 0, 0, 0, 256116935295, -27475825615, 107355007508, -66395613854,
      -10141014628, 3297282406, 20238178346, -336970062970, -79223443641],
    [0, 0, 0, 0, 0, 0, 0, 0, 331776654725, -114021611995, -45564875120, 68713709372,
      241051518619, 111424954481, -43964328247, 108466031358],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 72927124747, -39914924721, -18701404270, -45455717532,
      12192280500, -1933416927, -1561847296],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 443047365475, -23334937286, 80417059388, 35915175992,
      53364925191, 229713269896],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19141371526252, 3592541431409, -5811124831294,
      -6872008877562, 4620620416753],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11856961142077, 12615165004734, -15236154937926,
      -3363241554311],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26556359258354, -15297755889393, -5270937090064],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32856754439565, 6228719973038],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ]

private def sosSmallM : List (List Int) :=
  [ [1359, -128, -76, 0, -128, 1446, -392, 31, -76, -392, 959, 93, 0, 31, 93, 691],
    [-128, 111, 100, 100, 102, 52, 50, -6, 82, 68, -20, 9, 91, -24, 18, -57],
    [-76, 100, 371, 72, 82, 92, -32, -75, 299, 4, 68, 129, 27, -120, 156, 42],
    [0, 100, 72, 283, 91, 348, 39, 36, 27, 57, 9, 12, 247, 9, 48, 84],
    [-128, 102, 82, 91, 111, 52, 68, -24, 100, 59, -20, 18, 100, -6, 9, -57],
    [1446, 52, 92, 348, 52, 2469, -326, -104, 83, -326, 1181, 300, 348, -104, 300, 871],
    [-392, 50, -32, 39, 68, -326, 161, -12, 4, 125, -278, -39, 57, 24, -48, -201],
    [31, -6, -75, 36, -24, -104, -12, 139, -120, 24, -51, -108, 9, 67, -117, -20],
    [-76, 82, 299, 27, 100, 83, 4, -120, 371, -32, 68, 156, 72, -66, 120, 42],
    [-392, 68, 4, 57, 59, -326, 125, 24, -32, 161, -278, -48, 30, -12, -48, -210],
    [959, -20, 68, 9, -20, 1181, -278, -51, 68, -278, 791, 138, 18, -42, 138, 498],
    [93, 9, 129, 12, 18, 300, -39, -108, 156, -48, 138, 225, 48, -108, 90, 126],
    [0, 91, 27, 247, 100, 348, 57, 9, 72, 30, 18, 48, 283, 36, 12, 84],
    [31, -24, -120, 9, -6, -104, 24, 67, -66, -12, -42, -108, 36, 139, -108, -20],
    [93, 18, 156, 48, 9, 300, -48, -117, 120, -48, 138, 90, 12, -108, 225, 126],
    [691, -57, 42, 84, -57, 871, -201, -20, 42, -210, 498, 126, 84, -20, 126, 433] ]

private def sosWeights : List Int := [2, 162, 2, 18, 2, 162]

private def sosQFlat : List (List Int) :=
  [ [8, 4, 8, 0, 4, 14, -2, -6, 8, -2, 11, 3, 0, -6, 3, 3],
    [1, 0, -1, 0, 0, 2, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0],
    [17, -2, -3, -2, -2, 5, -6, 5, -3, -6, 9, -6, -2, 5, -6, 5],
    [4, -2, 0, -2, -2, 3, -2, -1, 0, -2, 2, 2, -2, -1, 2, 3],
    [5, 2, 6, 5, 2, 17, -3, 2, 6, -3, 9, 6, 5, 2, 6, 5],
    [1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] ]

private def sosLam : List (Nat × Nat × Nat × Nat × Int) :=
  [ (0, 1, 0, 1, 18), (0, 1, 0, 2, 18), (0, 1, 0, 3, 9), (0, 1, 1, 2, -18), (0, 1, 1, 3, 18),
    (0, 1, 2, 3, 27), (0, 2, 0, 1, 18), (0, 2, 0, 2, 81), (0, 2, 0, 3, 45), (0, 2, 1, 2, -36),
    (0, 2, 1, 3, 9), (0, 2, 2, 3, -27), (0, 3, 0, 1, 9), (0, 3, 0, 2, 45), (0, 3, 0, 3, 45),
    (0, 3, 1, 2, 18), (0, 3, 1, 3, 27), (0, 3, 2, 3, -36), (1, 2, 0, 1, -9), (1, 2, 0, 2, -36),
    (1, 2, 0, 3, 18), (1, 2, 1, 2, 45), (1, 2, 1, 3, -36), (1, 2, 2, 3, 9), (1, 3, 0, 1, 18),
    (1, 3, 0, 2, 9), (1, 3, 0, 3, 27), (1, 3, 1, 2, -36), (1, 3, 1, 3, 81), (1, 3, 2, 3, 9),
    (2, 3, 0, 1, 36), (2, 3, 0, 2, -36), (2, 3, 0, 3, -36), (2, 3, 2, 3, 144) ]

private def matGet (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

private def vecOuterAdd (w : Int) (row : List Int) (acc : List (List Int)) :
    List (List Int) :=
  List.zipWith (fun bi accRow ↦
    if bi == 0 then accRow
    else List.zipWith (fun bj v ↦ v + w * (bi * bj)) row accRow) row acc

private def btdbMat (s : List Int) (B : List (List Int)) : List (List Int) :=
  (List.zip s B).foldl (fun acc p ↦ vecOuterAdd p.1 p.2 acc)
    (List.replicate 16 (List.replicate 16 (0 : Int)))

private def pluckerTerm (t : Nat × Nat × Nat × Nat × Int) (i j : Nat) : Int :=
  let (a, c, b, d, m) := t
  let p1 := 4 * a + b
  let p2 := 4 * c + d
  let q1 := 4 * a + d
  let q2 := 4 * c + b
  (if i == p1 && j == p2 then m else 0) + (if i == p2 && j == p1 then m else 0) -
    (if i == q1 && j == q2 then m else 0) - (if i == q2 && j == q1 then m else 0)

private def pluckerSum (i j : Nat) : Int :=
  (sosLam.map fun t ↦ pluckerTerm t i j).sum

private theorem sos_btdb_eq :
    btdbMat sosS sosB = sosSmallM.map (List.map (sosFactor * ·)) := by decide

private theorem sos_smallM_eq : ∀ i j : Fin 16,
    matGet sosSmallM i.1 j.1 =
      matGet (btdbMat sosWeights sosQFlat) i.1 j.1 +
        pluckerSum i.1 j.1 - (if i = j then 9 else 0) := by decide

private theorem sos_cert_checks :
    (∀ p ∈ List.zip sosS sosB, 0 ≤ p.1) ∧
    (sosB.length = 16 ∧ (∀ r ∈ sosB, r.length = 16) ∧ sosS.length = 16) ∧
    (sosQFlat.length = 6 ∧ (∀ r ∈ sosQFlat, r.length = 16) ∧ sosWeights.length = 6) ∧
    (sosSmallM.length = 16 ∧ ∀ r ∈ sosSmallM, r.length = 16) ∧
    (∀ t ∈ sosLam, t.1 < 4 ∧ t.2.1 < 4 ∧ t.2.2.1 < 4 ∧ t.2.2.2.1 < 4) ∧
    0 < sosFactor := by decide

/-! ### Quadratic form bridge and main existence theorem -/

private lemma matGet_zipWith_outer (w : Int) (row : List Int) (acc : List (List Int))
    (hrow : row.length = 16) (hacc : acc.length = 16)
    (haccr : ∀ r ∈ acc, r.length = 16) (i j : Nat) (hi : i < 16) (hj : j < 16) :
    matGet (vecOuterAdd w row acc) i j =
      matGet acc i j + w * (row.getD i 0 * row.getD j 0) := by
  have hi1 : i < row.length := hrow ▸ hi
  have hi2 : i < acc.length := hacc ▸ hi
  have hmem : acc[i]'hi2 ∈ acc := List.getElem_mem hi2
  have hlenr : (acc[i]'hi2).length = 16 := haccr _ hmem
  have hj1 : j < row.length := hrow ▸ hj
  have hj2 : j < (acc[i]'hi2).length := hlenr ▸ hj
  simp only [matGet, vecOuterAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some]
  by_cases hbi : row[i]'hi1 = 0
  · simp [hbi]
  · simp [hbi, List.getElem?_zipWith, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2]

private lemma vecOuterAdd_shape (w : Int) (row : List Int) (acc : List (List Int))
    (hrow : row.length = 16) (hacc : acc.length = 16)
    (haccr : ∀ r ∈ acc, r.length = 16) :
    (vecOuterAdd w row acc).length = 16 ∧
      ∀ r ∈ vecOuterAdd w row acc, r.length = 16 := by
  refine ⟨by simp [vecOuterAdd, hrow, hacc], fun r hr ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
  have hka : k < acc.length := by simp [vecOuterAdd] at hk; omega
  simp only [vecOuterAdd, List.getElem_zipWith]
  split_ifs
  · exact haccr _ (List.getElem_mem hka)
  · simp [hrow, haccr _ (List.getElem_mem hka)]

private lemma foldl_vecOuterAdd_quad (l : List (Int × List Int))
    (hl : ∀ p ∈ l, p.2.length = 16) (acc : List (List Int)) (hacc : acc.length = 16)
    (haccr : ∀ r ∈ acc, r.length = 16) (z : Fin 16 → ℝ) :
    (∑ i : Fin 16, ∑ j : Fin 16,
      ((matGet (l.foldl (fun a p ↦ vecOuterAdd p.1 p.2 a) acc) i.1 j.1 : Int) : ℝ) *
        (z i * z j)) =
    (∑ i : Fin 16, ∑ j : Fin 16, ((matGet acc i.1 j.1 : Int) : ℝ) * (z i * z j)) +
      (l.map fun p ↦ (p.1 : ℝ) * (∑ i : Fin 16, (p.2.getD i.1 0 : ℝ) * z i) ^ 2).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons p tl ih =>
    have hp : p.2.length = 16 := hl p (by simp)
    have htl : ∀ q ∈ tl, q.2.length = 16 := fun q hq ↦ hl q (by simp [hq])
    obtain ⟨h1, h2⟩ := vecOuterAdd_shape p.1 p.2 acc hp hacc haccr
    rw [List.foldl_cons, ih htl _ h1 h2, List.map_cons, List.sum_cons]
    have hstep : (∑ i : Fin 16, ∑ j : Fin 16,
        ((matGet (vecOuterAdd p.1 p.2 acc) i.1 j.1 : Int) : ℝ) * (z i * z j)) =
        (∑ i : Fin 16, ∑ j : Fin 16, ((matGet acc i.1 j.1 : Int) : ℝ) * (z i * z j)) +
          (p.1 : ℝ) * (∑ i : Fin 16, (p.2.getD i.1 0 : ℝ) * z i) ^ 2 := by
      have hterm (i j : Fin 16) :
          ((matGet (vecOuterAdd p.1 p.2 acc) i.1 j.1 : Int) : ℝ) * (z i * z j) =
            ((matGet acc i.1 j.1 : Int) : ℝ) * (z i * z j) +
              (p.1 : ℝ) * (((p.2.getD i.1 0 : ℝ) * z i) * ((p.2.getD j.1 0 : ℝ) * z j)) := by
        rw [matGet_zipWith_outer p.1 p.2 acc hp hacc haccr i.1 j.1 i.2 j.2]
        push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hstep, add_assoc]

private lemma zeroMat_get (i j : Fin 16) :
    matGet (List.replicate 16 (List.replicate 16 (0 : Int))) i.1 j.1 = 0 := by
  revert i j; decide

private lemma btdbMat_quad (s : List Int) (B : List (List Int))
    (hB : ∀ r ∈ B, r.length = 16) (z : Fin 16 → ℝ) :
    (∑ i : Fin 16, ∑ j : Fin 16,
      ((matGet (btdbMat s B) i.1 j.1 : Int) : ℝ) * (z i * z j)) =
      ((List.zip s B).map fun p ↦
        (p.1 : ℝ) * (∑ i : Fin 16, (p.2.getD i.1 0 : ℝ) * z i) ^ 2).sum := by
  have hl : ∀ p ∈ List.zip s B, p.2.length = 16 := fun p hp ↦
    hB p.2 (List.of_mem_zip hp).2
  have h0len : (List.replicate 16 (List.replicate 16 (0 : Int))).length = 16 := by simp
  have h0r : ∀ r ∈ List.replicate 16 (List.replicate 16 (0 : Int)), r.length = 16 := by
    intro r hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr; simp
  rw [btdbMat, foldl_vecOuterAdd_quad _ hl _ h0len h0r]
  simp_rw [zeroMat_get]; simp

private lemma sum_ite_pair (p q : Fin 16) (c : ℝ) (z : Fin 16 → ℝ) :
    (∑ i : Fin 16, ∑ j : Fin 16,
      (if i.1 == p.1 && j.1 == q.1 then c else 0) * (z i * z j)) = c * (z p * z q) := by
  have hne : ∀ {a b : Fin 16}, a ≠ b → (a.1 == b.1) = false := fun h ↦
    beq_false_of_ne (Fin.val_ne_of_ne h)
  have h1 : (∑ i : Fin 16, ∑ j : Fin 16,
      (if i.1 == p.1 && j.1 == q.1 then c else 0) * (z i * z j)) =
      ∑ i : Fin 16, ∑ j : Fin 16,
        (if i = p then (if j = q then c * (z i * z j) else 0) else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i = p <;> by_cases hj : j = q
    · simp [hi, hj]
    · simp [hi, hj, hne hj]
    · simp [hi, hne hi]
    · simp [hi, hne hi]
  rw [h1]; simp

private lemma pluckerList_quad (l : List (Nat × Nat × Nat × Nat × Int))
    (hl : ∀ t ∈ l, t.1 < 4 ∧ t.2.1 < 4 ∧ t.2.2.1 < 4 ∧ t.2.2.2.1 < 4)
    (x y : EuclideanSpace ℝ (Fin 4)) :
    let z : Fin 16 → ℝ := fun i ↦ let p := finProdFinEquiv.symm i; x p.1 * y p.2
    (∑ i : Fin 16, ∑ j : Fin 16,
      (((l.map fun t ↦ pluckerTerm t i.1 j.1).sum : Int) : ℝ) * (z i * z j)) = 0 := by
  intro z
  induction l with
  | nil => simp
  | cons t tl ih =>
    have ht := hl t (by simp)
    have htl : ∀ u ∈ tl, u.1 < 4 ∧ u.2.1 < 4 ∧ u.2.2.1 < 4 ∧ u.2.2.2.1 < 4 := fun u hu ↦
      hl u (by simp [hu])
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [ih htl, add_zero]
    rcases t with ⟨a, c, b, d, m⟩
    let a' : Fin 4 := ⟨a, ht.1⟩
    let c' : Fin 4 := ⟨c, ht.2.1⟩
    let b' : Fin 4 := ⟨b, ht.2.2.1⟩
    let d' : Fin 4 := ⟨d, ht.2.2.2⟩
    let p1 := finProdFinEquiv (a', b')
    let p2 := finProdFinEquiv (c', d')
    let q1 := finProdFinEquiv (a', d')
    let q2 := finProdFinEquiv (c', b')
    have hp1 : p1.1 = 4 * a + b := by dsimp [p1, a', b', finProdFinEquiv]; omega
    have hp2 : p2.1 = 4 * c + d := by dsimp [p2, c', d', finProdFinEquiv]; omega
    have hq1 : q1.1 = 4 * a + d := by dsimp [q1, a', d', finProdFinEquiv]; omega
    have hq2 : q2.1 = 4 * c + b := by dsimp [q2, c', b', finProdFinEquiv]; omega
    have hsplit : ∀ i j : Fin 16,
        ((pluckerTerm (a, c, b, d, m) i.1 j.1 : Int) : ℝ) * (z i * z j) =
          (if i.1 == p1.1 && j.1 == p2.1 then (m : ℝ) else 0) * (z i * z j) +
          (if i.1 == p2.1 && j.1 == p1.1 then (m : ℝ) else 0) * (z i * z j) -
          (if i.1 == q1.1 && j.1 == q2.1 then (m : ℝ) else 0) * (z i * z j) -
          (if i.1 == q2.1 && j.1 == q1.1 then (m : ℝ) else 0) * (z i * z j) := fun i j ↦ by
      simp only [pluckerTerm, ← hp1, ← hp2, ← hq1, ← hq2]
      split_ifs <;> push_cast <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_pair]
    have hz1 : z p1 = x a' * y b' := by simp [z, p1]
    have hz2 : z p2 = x c' * y d' := by simp [z, p2]
    have hz3 : z q1 = x a' * y d' := by simp [z, q1]
    have hz4 : z q2 = x c' * y b' := by simp [z, q2]
    rw [hz1, hz2, hz3, hz4]; ring

private lemma sixPlane_term_eq (k : Fin 6) (x y : EuclideanSpace ℝ (Fin 4)) :
    let z : Fin 16 → ℝ := fun i ↦ let p := finProdFinEquiv.symm i; x p.1 * y p.2
    (648 : ℝ) * ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ ^ 2 =
      ((sosWeights.getD k.1 0 : Int) : ℝ) *
        (∑ i : Fin 16, (((sosQFlat.getD k.1 []).getD i.1 0 : Int) : ℝ) * z i) ^ 2 := by
  intro z
  let dens : Fin 6 → ℝ := ![18, 2, 18, 6, 18, 2]
  have hk_wt : ((sosWeights.getD k.1 0 : Int) : ℝ) * dens k ^ 2 = 648 := by
    fin_cases k <;> norm_num [sosWeights, dens]
  have hk_inner : ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ =
      (⟪pairU k, x⟫_ℝ * ⟪pairU k, y⟫_ℝ) / ‖pairU k‖ ^ 2 +
        (⟪pairV k, x⟫_ℝ * ⟪pairV k, y⟫_ℝ) / ‖pairV k‖ ^ 2 := by
    have heq := finFourSixPlaneSubspaces_eq_span_pair k
    have hsp := (starProjection_span_pair_inner (pair_orth k) (pairU_ne_zero k)
      (pairV_ne_zero k)).2 x y
    simpa [heq] using hsp
  have hk_proj : dens k * ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ =
      ∑ i : Fin 16, (((sosQFlat.getD k.1 []).getD i.1 0 : Int) : ℝ) * z i := by
    rw [hk_inner]
    have hsum_eq : (∑ i : Fin 16, (((sosQFlat.getD k.1 []).getD i.1 0 : Int) : ℝ) * z i) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (((sosQFlat.getD k.1 []).getD (finProdFinEquiv (a, b)).1 0 : Int) : ℝ) *
            (x a * y b) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (finProdFinEquiv (m := 4) (n := 4)) _ _ fun p ↦ ?_).symm
      simp [z]
    rw [hsum_eq]
    fin_cases k <;>
      simp [dens, pairU, pairV, sosQFlat, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
        Fin.sum_univ_four, finProdFinEquiv] <;> ring
  calc (648 : ℝ) * ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ ^ 2
      = ((sosWeights.getD k.1 0 : Int) : ℝ) *
          (dens k * ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ) ^ 2 := by
        rw [← hk_wt]; ring
    _ = ((sosWeights.getD k.1 0 : Int) : ℝ) *
          (∑ i : Fin 16, (((sosQFlat.getD k.1 []).getD i.1 0 : Int) : ℝ) * z i) ^ 2 := by
        rw [hk_proj]

private lemma matGet_map_mul (c : Int) (M : List (List Int)) (hM : M.length = 16)
    (hMr : ∀ r ∈ M, r.length = 16) (i j : Fin 16) :
    matGet (M.map (List.map (c * ·))) i.1 j.1 = c * matGet M i.1 j.1 := by
  have hi : i.1 < M.length := by rw [hM]; exact i.2
  have hj : j.1 < (M[i.1]'hi).length := by rw [hMr _ (List.getElem_mem hi)]; exact j.2
  simp [matGet, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

/-- The six 2-planes `InnerProductSpace.finFourSixPlaneSubspaces` perform subspace phase
retrieval in `EuclideanSpace ℝ (Fin 4)`. -/
theorem doesSubspacePhaseRetrieval_finFourSixPlaneSubspaces :
    DoesSubspacePhaseRetrieval ℝ finFourSixPlaneSubspaces := by
  refine doesSubspacePhaseRetrieval_of_sum_sq_inner_starProjection_ge finFourSixPlaneSubspaces
    (c := 1 / 72) (by norm_num) fun x y ↦ ?_
  let z : Fin 16 → ℝ := fun i ↦ let p := finProdFinEquiv.symm i; x p.1 * y p.2
  have h_btdb_nonneg : 0 ≤ (sosFactor : ℝ) *
      (∑ i : Fin 16, ∑ j : Fin 16, ((matGet sosSmallM i.1 j.1 : Int) : ℝ) * (z i * z j)) := by
    have hmul : (sosFactor : ℝ) *
        (∑ i : Fin 16, ∑ j : Fin 16, ((matGet sosSmallM i.1 j.1 : Int) : ℝ) * (z i * z j)) =
        ∑ i : Fin 16, ∑ j : Fin 16,
          ((matGet (btdbMat sosS sosB) i.1 j.1 : Int) : ℝ) * (z i * z j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sos_btdb_eq, matGet_map_mul sosFactor sosSmallM sos_cert_checks.2.2.2.1.1
        sos_cert_checks.2.2.2.1.2]
      push_cast; ring
    rw [hmul, btdbMat_quad sosS sosB sos_cert_checks.2.1.2.1 z]
    refine List.sum_nonneg fun r hr ↦ ?_
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    exact mul_nonneg (by exact_mod_cast sos_cert_checks.1 p hp) (sq_nonneg _)
  have h_smallM_val :
      (∑ i : Fin 16, ∑ j : Fin 16, ((matGet sosSmallM i.1 j.1 : Int) : ℝ) * (z i * z j)) =
        648 * (∑ k : Fin 6, ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ ^ 2) -
          9 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    have hsplit : ∀ i j : Fin 16,
        ((matGet sosSmallM i.1 j.1 : Int) : ℝ) * (z i * z j) =
          ((matGet (btdbMat sosWeights sosQFlat) i.1 j.1 : Int) : ℝ) * (z i * z j) +
          ((pluckerSum i.1 j.1 : Int) : ℝ) * (z i * z j) -
          (if i = j then (9 : ℝ) * (z i * z j) else 0) := fun i j ↦ by
      rw [sos_smallM_eq i j]
      split_ifs <;> push_cast <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA0 : (∑ i : Fin 16, ∑ j : Fin 16,
        ((matGet (btdbMat sosWeights sosQFlat) i.1 j.1 : Int) : ℝ) * (z i * z j)) =
        648 * ∑ k : Fin 6, ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ ^ 2 := by
      rw [btdbMat_quad sosWeights sosQFlat sos_cert_checks.2.2.1.2.1 z,
        Finset.mul_sum, Fin.sum_univ_six]
      have h0 := sixPlane_term_eq 0 x y
      have h1 := sixPlane_term_eq 1 x y
      have h2 := sixPlane_term_eq 2 x y
      have h3 := sixPlane_term_eq 3 x y
      have h4 := sixPlane_term_eq 4 x y
      have h5 := sixPlane_term_eq 5 x y
      rw [show ((0 : Fin 6) : ℕ) = 0 from rfl] at h0
      rw [show ((1 : Fin 6) : ℕ) = 1 from rfl] at h1
      rw [show ((2 : Fin 6) : ℕ) = 2 from rfl] at h2
      rw [show ((3 : Fin 6) : ℕ) = 3 from rfl] at h3
      rw [show ((4 : Fin 6) : ℕ) = 4 from rfl] at h4
      rw [show ((5 : Fin 6) : ℕ) = 5 from rfl] at h5
      simp only [sosWeights, sosQFlat, List.zip, List.zipWith, List.map, List.sum_cons,
        List.sum_nil, add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 ⊢
      linarith [h0, h1, h2, h3, h4, h5]
    have hPl : (∑ i : Fin 16, ∑ j : Fin 16, (pluckerSum i.1 j.1 : ℝ) * (z i * z j)) = 0 :=
      pluckerList_quad sosLam sos_cert_checks.2.2.2.2.1 x y
    have hNorm : (∑ i : Fin 16, ∑ j : Fin 16, if i = j then (9 : ℝ) * (z i * z j) else 0) =
        9 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
      have hdiag : (∑ i : Fin 16, ∑ j : Fin 16, if i = j then (9 : ℝ) * (z i * z j) else 0) =
          9 * ∑ i : Fin 16, z i ^ 2 := by
        simp [sq, Finset.mul_sum]
      have hsq : ∑ i : Fin 16, z i ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
        have heq : ∑ i : Fin 16, z i ^ 2 = ∑ a : Fin 4, ∑ b : Fin 4, (x a * y b) ^ 2 := by
          rw [← Fintype.sum_prod_type']
          refine (Fintype.sum_equiv (finProdFinEquiv (m := 4) (n := 4)) _ _ fun p ↦ ?_).symm
          simp [z]
        rw [heq]
        simp_rw [mul_pow, ← Finset.sum_mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
          sq_abs]
      rw [hdiag, hsq]
    rw [hA0, hPl, hNorm]; ring
  have hfac : (0 : ℝ) < (sosFactor : ℝ) := Int.cast_pos.mpr sos_cert_checks.2.2.2.2.2
  have hnonneg : 0 ≤ 648 * (∑ k : Fin 6, ⟪(finFourSixPlaneSubspaces k).starProjection x, y⟫_ℝ ^ 2) -
      9 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    rw [← h_smallM_val]
    exact nonneg_of_mul_nonneg_right h_btdb_nonneg hfac
  linarith

/-- **Wang–Xu six-plane construction**: there exists a family of six 2-dimensional subspaces of
`ℝ⁴` performing subspace phase retrieval. -/
theorem exists_six_twoDim_subspace_phaseRetrieval_finFour :
    ∃ W : Fin 6 → Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      (∀ i, Module.finrank ℝ (W i) = 2) ∧ DoesSubspacePhaseRetrieval ℝ W :=
  ⟨finFourSixPlaneSubspaces, finrank_finFourSixPlaneSubspaces,
    doesSubspacePhaseRetrieval_finFourSixPlaneSubspaces⟩

end InnerProductSpace
