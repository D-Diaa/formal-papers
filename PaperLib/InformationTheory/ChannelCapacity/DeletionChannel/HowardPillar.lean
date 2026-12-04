module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Vector.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Reference Operators, Exact Code and Logarithm Tables, and Howard Potential Certificates

This module formalizes the exact integer arithmetic data and operators for the finite-window
predictive converse on the binary deletion channel at reference deletion probability
$d_0 = 13/20$:

- **Six-bit context shift and exact code numerator table**: the 6-bit context transition map
  `contextShift` ($\sigma_c(i) = (2i + c) \bmod 64$), the 128 exact integer code numerators
  `howardCodeNumerator` ($N_{i,c}$ with denominator $D = 2^{55}$), and the real code weights
  `howardCodeWeight` ($w_{i,c} = N_{i,c} / 2^{55} \in [0, 3]$).
- **Exact 32-piece affine logarithm enclosure**: the scale parameters (`howardScaleS`,
  `howardDenomD`, `howardPotentialScaleP`, `howardBiasE`, `howardScaleQ`, `howardLog2UpperU2`,
  `howardLog20LowerL20`, `howardPackedLog2Z2`), the 32-piece packed affine coefficients
  `howardLogTableC` ($C_j$) and `howardLogTableV` ($V_j$), normalized binary exponent
  `howardExponentK`, 16-bit normalized mantissa `howardMantissaM` with dyadic enclosure bounds
  $65536 \le M < 131072$ and $2^K M \le 65536 a < 2^K (M + 1)$, packed pair `howardLogPair`, and
  certified integer logarithm endpoints `howardLogLower` ($\ell(a)$) and `howardLogUpper` ($u(a)$).
- **Exact integer reference filter and adjoint operators**: the context pushforward
  `howardIntPushM` ($M_c$) with explicit two-element fiber decomposition `howardIntPushM_eq_ite`,
  the integer forward step `howardIntForwardG` ($G_c = 13 I + 7 M_c$), the integer adjoint step
  `howardIntAdjointT` ($T_c$), the word reference numerator `howardRefNumerator`
  ($q^{\mathrm{int}}$) with total mass $64 \cdot 20^m$ and pointwise lower bound
  $13^m \le q^{\mathrm{int}}_i$, and the iterated word adjoint `howardWordAdjoint` ($T_s$) with
  monotonicity and constant-vector scaling.
- **Integer Bellman gradient, threshold, and hypothesis-sharpness counterexamples**: the integer
  gradient majorant `howardGradientInt` ($a_i$), potential increment `howardDeltaInt` ($\Delta$),
  integer threshold `howardThresholdInt` ($b(H, H')$) with range bounds
  $0 \le b(H, H') < 2^{113}$ for $0 \le H, H' < 65536$, window transition `windowSucc`, integer
  verification predicate `howardIntegerCheck`, and sharpness theorems proving that window length
  $m = 0$ fails `howardIntegerCheck` for every potential and that dropping the upper bound
  $H' < 65536$ allows $b(H, H') < 0$.
- **Stationary de Bruijn fixed points, exact window-zero slack maximum, and window-26 potential
  certificates**: fixed-point transition invariance `windowSucc_replicate` and potential
  independence `howardIntegerCheck_replicate_iff`, the exact window-zero maximum slack
  `howardWindowZeroMaxSlack` with universal upper bound
  `howardGradientInt_nil_sub_howardBiasE_le` and attainment at $(c, i) = (\mathrm{true}, 17)$, and
  the window-26 integer potential certificate predicate `IsHoward26Potential`.

## Main declarations

- `PaperLib.InformationTheory.contextShift`, `PaperLib.InformationTheory.howardCodeNumerator`,
  `PaperLib.InformationTheory.howardCodeWeight`,
  `PaperLib.InformationTheory.howardCodeWeight_nonneg`,
  `PaperLib.InformationTheory.howardCodeWeight_le_three`
- `PaperLib.InformationTheory.howardLogTableC`, `PaperLib.InformationTheory.howardLogTableV`,
  `PaperLib.InformationTheory.howardExponentK`, `PaperLib.InformationTheory.howardMantissaM`,
  `PaperLib.InformationTheory.howardPieceIndex`, `PaperLib.InformationTheory.howardLogPair`,
  `PaperLib.InformationTheory.howardLogLower`, `PaperLib.InformationTheory.howardLogUpper`
- `PaperLib.InformationTheory.howardIntPushM`,
  `PaperLib.InformationTheory.howardIntPushM_eq_ite`,
  `PaperLib.InformationTheory.howardIntForwardG`,
  `PaperLib.InformationTheory.howardIntAdjointT`,
  `PaperLib.InformationTheory.howardRefNumerator`,
  `PaperLib.InformationTheory.sum_howardRefNumerator`,
  `PaperLib.InformationTheory.pow_thirteen_le_howardRefNumerator`,
  `PaperLib.InformationTheory.howardWordAdjoint`,
  `PaperLib.InformationTheory.howardWordAdjoint_mono`,
  `PaperLib.InformationTheory.howardWordAdjoint_const`
- `PaperLib.InformationTheory.howardGradientInt`, `PaperLib.InformationTheory.howardDeltaInt`,
  `PaperLib.InformationTheory.howardThresholdInt`, `PaperLib.InformationTheory.windowTakePad`,
  `PaperLib.InformationTheory.windowSucc`, `PaperLib.InformationTheory.howardIntegerCheck`
- `PaperLib.InformationTheory.neg_two_pow_23_le_howardDeltaInt`,
  `PaperLib.InformationTheory.howardThresholdInt_nonneg`,
  `PaperLib.InformationTheory.howardThresholdInt_lt_two_pow_113`,
  `PaperLib.InformationTheory.not_howardIntegerCheck_const_windowZero`,
  `PaperLib.InformationTheory.exists_howardThresholdInt_neg_of_unbounded`
- `PaperLib.InformationTheory.windowSucc_replicate`,
  `PaperLib.InformationTheory.howardIntegerCheck_replicate_iff`,
  `PaperLib.InformationTheory.howardWindowZeroMaxSlack`,
  `PaperLib.InformationTheory.howardGradientInt_nil_sub_howardBiasE_le`,
  `PaperLib.InformationTheory.howardGradientInt_nil_true_seventeen_sub_howardBiasE`,
  `PaperLib.InformationTheory.IsHoward26Potential`,
  `PaperLib.InformationTheory.isHoward26Potential_iff`

## References

- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, Wiley, 2006,
  `doi:10.1002/047174882x`, ISBN `978-0-471-24195-9`.
- Imre Csiszár and János Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, Cambridge University Press, 2011, ISBN `978-0-521-19681-9`.
- Dario Fertonani and Tolga M. Duman, "Novel Bounds on the Capacity of the Binary Deletion
  Channel", *IEEE Transactions on Information Theory*, 2010, `doi:10.1109/tit.2010.2046210`.
- Mahdi Cheraghchi, "Capacity upper bounds for deletion-type channels", *Proceedings of the 50th
  Annual ACM SIGACT Symposium on Theory of Computing*, 2018, `doi:10.1145/3188745.3188768`.
- Michael Mitzenmacher, "A survey of results for deletion channels and related synchronization
  channels", *Probability Surveys*, 2009, `doi:10.1214/08-ps141`.
-/

public section

namespace PaperLib.InformationTheory

/-! ### Six-bit context shift and exact code numerator table -/

/-- Six-bit output context transition $\sigma_c(i) = (2i + c) \bmod 64$ on $\mathrm{Fin}\,64$
when prepending a bit $c \in \mathrm{Bool}$. -/
def contextShift (c : Bool) (i : Fin 64) : Fin 64 :=
  ⟨(2 * i.val + c.toNat) % 64, Nat.mod_lt _ (by decide)⟩

theorem contextShift_def (c : Bool) (i : Fin 64) :
    contextShift c i = ⟨(2 * i.val + c.toNat) % 64, Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem val_contextShift (c : Bool) (i : Fin 64) :
    (contextShift c i).val = (2 * i.val + c.toNat) % 64 := by
  rfl

/-- Exact 64-entry table of integer code numerators $N_{i,0}$ ($c = \mathrm{false}$) for
$i = 0, \dots, 63$. -/
@[expose]
def howardCodeTableZero : Array ℕ := #[
  8140985237798599, 66873931902426304, 19879035082725536, 82703681629426432,
  16253725455866406, 39691610129809872, 13637566269366960, 85546870989978176,
  14432245113150018, 30314556834137416, 30330665508747488, 64538358005372064,
  15011650986123108, 53177359053108936, 12102715404927432, 91429160876521520,
  12255517331836568, 26180352673880852, 22362029444810328, 46365696235847392,
  21709748934760232, 35746989920010232, 40492742859816456, 73858156317735360,
  14701452053380894, 51128121200576008, 40211621795473736, 56657164459430400,
  16141801286849876, 60542399330254304, 21275323130904828, 90541051759959888,
  10179901224578372, 56473662083282152, 19177520510604684, 68067766045868232,
  20143472611901056, 29911154338323744, 23657653026803248, 70552891808698168,
  13884656710800832, 29606341183199600, 34161217403479312, 50572492398644336,
  25009246527530016, 52116956249653944, 46524085925533016, 80672814765149840,
  9873133277626622, 80814422296251424, 23452645434471648, 69943199371999512,
  18700356812023332, 40162817189987136, 41494684372764712, 70910997599424808,
  11541016200305046, 74495464092136672, 35465015548196632, 65828165595572704,
  12589933945592770, 58802627644078896, 17819301423540656, 100379572983432992
]

/-- Exact 64-entry table of integer code numerators $N_{i,1}$ ($c = \mathrm{true}$) for
$i = 0, \dots, 63$. -/
@[expose]
def howardCodeTableOne : Array ℕ := #[
  100381493485016752, 16802802218158854, 59583145120762928, 11839583596344262,
  68340830244727080, 32607190098165324, 76217273187066688, 11136585844599798,
  73652856759482000, 42449717367346168, 42429379754296720, 17722545547055206,
  71882938506889416, 23156126773920168, 81687641146737856, 9824405767541486,
  81108917930130112, 48189955664327472, 54622984962053256, 27410516726943052,
  55858540885961120, 36312140296164672, 31918081389777512, 14366713149911624,
  72820548832190976, 24342698114409384, 32157647421268008, 21300509752417452,
  68646935688668416, 19438124008426808, 56706926374105728, 10011100686904910,
  89753600394574384, 21393702844091528, 61121727051520440, 16354331693356560,
  59020023253528424, 42963717108079136, 52295606860683904, 15464707175748434,
  75402036593447184, 43358185484296368, 37965987263737208, 24677437257282220,
  50030991897680784, 23760906523063720, 27300810438840792, 12372093880466334,
  91195587395410656, 12334104181822422, 52653206695368352, 15677655158896560,
  62207262962683520, 32199483061127640, 31083385827777204, 15341190978643718,
  83887581053610736, 14165441842135428, 36598760616713992, 17207511417398896,
  79870137884132624, 20246693290618700, 64300980547725592, 8141310872402782
]

/-- Exact integer code numerator $N_{i,c}$ for 6-bit output context $i \in \mathrm{Fin}\,64$ and
prepended bit $c \in \mathrm{Bool}$, with common denominator $D = 2^{55}$. -/
def howardCodeNumerator (i : Fin 64) (c : Bool) : ℕ :=
  if c then howardCodeTableOne.getD i.val 0 else howardCodeTableZero.getD i.val 0

theorem howardCodeNumerator_def (i : Fin 64) (c : Bool) :
    howardCodeNumerator i c =
      if c then howardCodeTableOne.getD i.val 0 else howardCodeTableZero.getD i.val 0 := by
  rfl

/-- Every exact code numerator $N_{i,c}$ is at most $3 \cdot 2^{55}$. -/
theorem howardCodeNumerator_le (i : Fin 64) (c : Bool) :
    howardCodeNumerator i c ≤ 3 * 2 ^ 55 := by
  revert i c
  decide

/-- Real code weight $w_{i,c} = N_{i,c} / 2^{55}$ for context $i \in \mathrm{Fin}\,64$ and bit
$c \in \mathrm{Bool}$. -/
noncomputable def howardCodeWeight (i : Fin 64) (c : Bool) : ℝ :=
  (howardCodeNumerator i c : ℝ) / (2 ^ 55 : ℝ)

theorem howardCodeWeight_def (i : Fin 64) (c : Bool) :
    howardCodeWeight i c = (howardCodeNumerator i c : ℝ) / (2 ^ 55 : ℝ) := by
  rfl

/-- Every code weight $w_{i,c}$ is nonnegative. -/
theorem howardCodeWeight_nonneg (i : Fin 64) (c : Bool) :
    0 ≤ howardCodeWeight i c := by
  rw [howardCodeWeight_def]
  positivity

/-- Every code weight $w_{i,c}$ is at most $3$. -/
theorem howardCodeWeight_le_three (i : Fin 64) (c : Bool) :
    howardCodeWeight i c ≤ 3 := by
  rw [howardCodeWeight_def, div_le_iff₀ (by positivity)]
  have hle : ((howardCodeNumerator i c : ℕ) : ℝ) ≤ ((3 * 2 ^ 55 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (howardCodeNumerator_le i c)
  exact le_trans hle (by norm_num)

/-! ### Exact 32-piece affine logarithm enclosure -/

/-- Exact 32-entry array of packed constant terms $C_j$ ($0 \le j < 32$) for the affine logarithm
table. -/
@[expose]
def howardLogArrayC : Array ℕ := #[
  3029110255766351240742567951,
  626973476636423485346604672103,
  1232299879142570971276078181558,
  1820087069255880127219887041878,
  2391322622363278445674133931514,
  2946913039194004356790734393508,
  3487692358087906409303199369574,
  4014429617625758289725741863820,
  4527835532524385841913716677158,
  5028568172134788765222313786618,
  5517238032226849728358099019438,
  5994412608490592564188146453934,
  6460620208205356964418398600853,
  6916353572940526883191379805296,
  7362072970654112404502366943658,
  7798208953905263875472675863143,
  8225164955827671911347441315920,
  8643319380034990482345557886505,
  9053027779587140388379336067363,
  9454624546638279434554592189628,
  9848424624276205727343328918902,
  10234724977023008254414351955500,
  10613805873676990002616618146604,
  10985932185668302841952316483070,
  11351354505817082107913754575952,
  11710310079451300466046686077986,
  12063023765334560199628273506111,
  12409708959368355956599175925648,
  12750568261755467663416902264297,
  13085794196810361025276224982142,
  13415569934282221040373776930393,
  13740069885295466045168825898173
]

/-- Exact 32-entry array of packed slope terms $V_j$ ($0 \le j < 32$) for the affine logarithm
table. -/
@[expose]
def howardLogArrayV : Array ℕ := #[
  304723702261735822664128779,
  295627465185037053085388339,
  287058565181173418458707781,
  278972398022974689088292508,
  271329321657426463147717584,
  264093881442419070878775134,
  257234293637913510724029067,
  250722039577571827716679498,
  244531367606667123322669097,
  238639034827666523506960442,
  233024011952325999380710151,
  227667132813552966719788163,
  222551020578429991126571262,
  217659792600309608677117211,
  212978931291605809954303432,
  208495173443329597790517298,
  204196288864160102753036743,
  200071117273932730563133477,
  196109310049222130162350366,
  192301367116830341131604653,
  188638489379834204014775029,
  185112523377353139190046782,
  181715961284549146869911790,
  178441811785418291134307211,
  175283544732558478801960628,
  172235128040657606849493280,
  169290953899517267573213600,
  166445728093588306331807508,
  163694543788947116384544885,
  161032844639807491472176328,
  158456332554800257269175077,
  155960949250229197674185394
]

/-- Packed constant term $C_j$ ($0 \le j < 32$) of the 32-piece affine logarithm table. -/
def howardLogTableC (j : Fin 32) : ℕ :=
  howardLogArrayC.getD j.val 0

theorem howardLogTableC_def (j : Fin 32) :
    howardLogTableC j = howardLogArrayC.getD j.val 0 := by
  rfl

/-- Packed slope term $V_j$ ($0 \le j < 32$) of the 32-piece affine logarithm table. -/
def howardLogTableV (j : Fin 32) : ℕ :=
  howardLogArrayV.getD j.val 0

theorem howardLogTableV_def (j : Fin 32) :
    howardLogTableV j = howardLogArrayV.getD j.val 0 := by
  rfl

/-- Logarithm scale $S = 2^{40}$ used for certified integer logarithm endpoints. -/
def howardScaleS : ℕ := 2 ^ 40

theorem howardScaleS_def : howardScaleS = 2 ^ 40 := by rfl

/-- Code-weight denominator $D = 2^{55}$. -/
def howardDenomD : ℕ := 2 ^ 55

theorem howardDenomD_def : howardDenomD = 2 ^ 55 := by rfl

/-- Potential quantization scale $P = 65536 = 2^{16}$. -/
def howardPotentialScaleP : ℕ := 65536

theorem howardPotentialScaleP_def : howardPotentialScaleP = 65536 := by rfl

/-- Nonnegativity bias $E = 2^{112}$ added to integer gradient and threshold comparisons. -/
def howardBiasE : ℕ := 2 ^ 112

theorem howardBiasE_def : howardBiasE = 2 ^ 112 := by rfl

/-- Combined gradient denominator scale $Q = 20 D S = 20 \cdot 2^{95}$. -/
def howardScaleQ : ℕ := 20 * howardDenomD * howardScaleS

theorem howardScaleQ_def : howardScaleQ = 20 * howardDenomD * howardScaleS := by rfl

/-- Certified integer upper numerator $U_2 = 762123384787$ for $S \log 2$, satisfying
$(U_2 - 3)/S \le \log 2 \le U_2/S$. -/
def howardLog2UpperU2 : ℕ := 762123384787

theorem howardLog2UpperU2_def : howardLog2UpperU2 = 762123384787 := by rfl

/-- Certified integer lower numerator $L_{20} = 3293842468468$ for $S \log 20$, satisfying
$L_{20}/S \le \log 20$. -/
def howardLog20LowerL20 : ℕ := 3293842468468

theorem howardLog20LowerL20_def : howardLog20LowerL20 = 3293842468468 := by rfl

/-- Packed two-lane increment $Z_2 = (U_2 - 3) + 2^{64} U_2 = 14058695031755056497480129050576$
for binary exponent scaling in the affine logarithm lookup. -/
def howardPackedLog2Z2 : ℕ := 14058695031755056497480129050576

theorem howardPackedLog2Z2_def :
    howardPackedLog2Z2 = 14058695031755056497480129050576 := by
  rfl

/-- Exact two-lane decomposition $Z_2 = (U_2 - 3) + 2^{64} U_2$. -/
theorem howardPackedLog2Z2_eq :
    howardPackedLog2Z2 = (howardLog2UpperU2 - 3) + 2 ^ 64 * howardLog2UpperU2 := by
  decide

/-- Binary exponent $K(a) = \lfloor \log_2 a \rfloor$ of a positive integer $a$. -/
def howardExponentK (a : ℕ) : ℕ := Nat.log2 a

theorem howardExponentK_def (a : ℕ) : howardExponentK a = Nat.log2 a := by rfl

/-- Normalized 16-bit mantissa $M(a) = \lfloor 65536 a / 2^{K(a)} \rfloor$. -/
def howardMantissaM (a : ℕ) : ℕ := (a * 65536) / (2 ^ Nat.log2 a)

theorem howardMantissaM_def (a : ℕ) :
    howardMantissaM a = (a * 65536) / (2 ^ Nat.log2 a) := by
  rfl

/-- Lower dyadic normalization bound $2^{K(a)} M(a) \le 65536 a$. -/
theorem two_pow_mul_howardMantissaM_le (a : ℕ) :
    2 ^ howardExponentK a * howardMantissaM a ≤ a * 65536 := by
  rw [howardExponentK_def, howardMantissaM_def]
  exact Nat.mul_div_le (a * 65536) (2 ^ Nat.log2 a)

/-- Upper dyadic normalization bound $65536 a < 2^{K(a)} (M(a) + 1)$. -/
theorem mul_lt_two_pow_mul_howardMantissaM_add_one (a : ℕ) :
    a * 65536 < 2 ^ howardExponentK a * (howardMantissaM a + 1) := by
  rw [howardExponentK_def, howardMantissaM_def]
  exact Nat.lt_mul_div_succ (a * 65536) (Nat.pos_of_ne_zero (by positivity))

/-- For every positive integer $a > 0$, the normalized mantissa satisfies $65536 \le M(a)$. -/
theorem le_howardMantissaM {a : ℕ} (ha : 0 < a) :
    65536 ≤ howardMantissaM a := by
  rw [howardMantissaM_def]
  have hlog : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (Nat.ne_of_gt ha)
  have hmul : 2 ^ Nat.log2 a * 65536 ≤ a * 65536 := Nat.mul_le_mul_right 65536 hlog
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)

/-- For every natural number $a$, the normalized mantissa satisfies $M(a) < 131072$. -/
theorem howardMantissaM_lt (a : ℕ) :
    howardMantissaM a < 131072 := by
  rw [howardMantissaM_def]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hlog : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at hlog
    linarith

/-- Affine piece index $j(M) = \lfloor (M - 65536) / 2048 \rfloor \bmod 32 \in \mathrm{Fin}\,32$. -/
def howardPieceIndex (M : ℕ) : Fin 32 :=
  ⟨((M - 65536) / 2048) % 32, Nat.mod_lt _ (by decide)⟩

theorem howardPieceIndex_def (M : ℕ) :
    howardPieceIndex M = ⟨((M - 65536) / 2048) % 32, Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem val_howardPieceIndex (M : ℕ) :
    (howardPieceIndex M).val = ((M - 65536) / 2048) % 32 := by
  rfl

/-- Packed two-lane affine logarithm pair
$P_{M,K} = C_j + t V_j + 2^{64} \lfloor V_j / 2^{64} \rfloor + K Z_2$ where
$j = \lfloor (M - 65536) / 2048 \rfloor$ and $t = M \bmod 2048$. -/
def howardLogPair (M K : ℕ) : ℕ :=
  let j := howardPieceIndex M
  let t := M % 2048
  howardLogTableC j + t * howardLogTableV j +
    2 ^ 64 * (howardLogTableV j / 2 ^ 64) + K * howardPackedLog2Z2

theorem howardLogPair_def (M K : ℕ) :
    howardLogPair M K =
      howardLogTableC (howardPieceIndex M) + (M % 2048) * howardLogTableV (howardPieceIndex M) +
        2 ^ 64 * (howardLogTableV (howardPieceIndex M) / 2 ^ 64) + K * howardPackedLog2Z2 := by
  rfl

/-- Certified integer lower logarithm endpoint $\ell(a) = (P_{M(a),K(a)} \bmod 2^{64}) - 64$. -/
def howardLogLower (a : ℕ) : ℤ :=
  ((howardLogPair (howardMantissaM a) (howardExponentK a) % (2 ^ 64) : ℕ) : ℤ) - 64

theorem howardLogLower_def (a : ℕ) :
    howardLogLower a =
      ((howardLogPair (howardMantissaM a) (howardExponentK a) % (2 ^ 64) : ℕ) : ℤ) - 64 := by
  rfl

/-- Certified integer upper logarithm endpoint
$u(a) = (\lfloor P_{M(a),K(a)} / 2^{64} \rfloor \bmod 2^{64}) - 64$. -/
def howardLogUpper (a : ℕ) : ℤ :=
  (((howardLogPair (howardMantissaM a) (howardExponentK a) / (2 ^ 64)) % (2 ^ 64) : ℕ) : ℤ) - 64

theorem howardLogUpper_def (a : ℕ) :
    howardLogUpper a =
      (((howardLogPair (howardMantissaM a) (howardExponentK a) / (2 ^ 64)) % (2 ^ 64) : ℕ) : ℤ) -
        64 := by
  rfl

/-! ### Exact integer reference operators and word adjoints -/

/-- Context pushforward operator $(M_c v)_j = \sum_{i : \sigma_c(i) = j} v_i$ on
$\mathbb{N}^{64}$. -/
def howardIntPushM (c : Bool) (v : Fin 64 → ℕ) (j : Fin 64) : ℕ :=
  ∑ i : Fin 64, if contextShift c i = j then v i else 0

theorem howardIntPushM_def (c : Bool) (v : Fin 64 → ℕ) (j : Fin 64) :
    howardIntPushM c v j = ∑ i : Fin 64, if contextShift c i = j then v i else 0 := by
  rfl

/-- Explicit two-element fiber formula for the context pushforward operator $M_c$:
$(M_c v)_j = v_{\lfloor j/2 \rfloor} + v_{\lfloor j/2 \rfloor + 32}$ when $j \bmod 2 = c$, and $0$
otherwise. -/
theorem howardIntPushM_eq_ite (c : Bool) (v : Fin 64 → ℕ) (j : Fin 64) :
    howardIntPushM c v j =
      if j.val % 2 = c.toNat then
        v ⟨j.val / 2, by omega⟩ + v ⟨j.val / 2 + 32, by omega⟩
      else 0 := by
  rw [howardIntPushM_def]
  have hc : c.toNat < 2 := Bool.toNat_lt c
  split_ifs with hj
  · let i₀ : Fin 64 := ⟨j.val / 2, by omega⟩
    let i₁ : Fin 64 := ⟨j.val / 2 + 32, by omega⟩
    have hne : i₀ ≠ i₁ := by
      simp only [ne_eq, Fin.ext_iff, i₀, i₁]
      omega
    have hiff : ∀ i : Fin 64, contextShift c i = j ↔ i = i₀ ∨ i = i₁ := by
      intro i
      simp only [Fin.ext_iff, val_contextShift, i₀, i₁]
      omega
    have hsplit : ∀ i : Fin 64,
        (if contextShift c i = j then v i else 0) =
          (if i = i₀ then v i else 0) + (if i = i₁ then v i else 0) := by
      intro i
      by_cases h0 : i = i₀
      · have hcs : contextShift c i = j := (hiff i).mpr (Or.inl h0)
        subst h0
        simp [hcs, hne]
      · by_cases h1 : i = i₁
        · have hcs : contextShift c i = j := (hiff i).mpr (Or.inr h1)
          subst h1
          simp [hcs, Ne.symm hne]
        · have hcs : contextShift c i ≠ j := by
            intro h
            rcases (hiff i).mp h with rfl | rfl
            · exact h0 rfl
            · exact h1 rfl
          simp [hcs, h0, h1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [i₀, i₁]
  · apply Finset.sum_eq_zero
    intro i _
    split_ifs with h
    · exfalso
      have hval : (2 * i.val + c.toNat) % 64 = j.val := by
        simpa [Fin.ext_iff] using h
      omega
    · rfl

/-- Total mass conservation for the context pushforward operator $M_c$:
$\sum_{j} (M_c v)_j = \sum_{i} v_i$. -/
theorem sum_howardIntPushM (c : Bool) (v : Fin 64 → ℕ) :
    (∑ j : Fin 64, howardIntPushM c v j) = ∑ i : Fin 64, v i := by
  simp only [howardIntPushM_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- Integer forward reference step $G_c v = 13 v + 7 M_c v$ at reference deletion parameter
$d_0 = 13/20$. -/
def howardIntForwardG (c : Bool) (v : Fin 64 → ℕ) (j : Fin 64) : ℕ :=
  13 * v j + 7 * howardIntPushM c v j

theorem howardIntForwardG_def (c : Bool) (v : Fin 64 → ℕ) (j : Fin 64) :
    howardIntForwardG c v j = 13 * v j + 7 * howardIntPushM c v j := by
  rfl

/-- Total mass scaling for the integer forward step $G_c$:
$\sum_{j} (G_c v)_j = 20 \sum_{i} v_i$. -/
theorem sum_howardIntForwardG (c : Bool) (v : Fin 64 → ℕ) :
    (∑ j : Fin 64, howardIntForwardG c v j) = 20 * ∑ i : Fin 64, v i := by
  simp only [howardIntForwardG_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_howardIntPushM]
  omega

/-- Integer adjoint step $(T_c v)_i = 13 v_i + 7 v_{\sigma_c(i)}$ on $\mathbb{Z}^{64}$. -/
def howardIntAdjointT (c : Bool) (v : Fin 64 → ℤ) (i : Fin 64) : ℤ :=
  13 * v i + 7 * v (contextShift c i)

theorem howardIntAdjointT_def (c : Bool) (v : Fin 64 → ℤ) (i : Fin 64) :
    howardIntAdjointT c v i = 13 * v i + 7 * v (contextShift c i) := by
  rfl

/-- Exact duality between the integer forward step $G_c$ and the integer adjoint step $T_c$:
$\sum_{j} (G_c u)_j v_j = \sum_{i} u_i (T_c v)_i$. -/
theorem sum_howardIntForwardG_mul_eq_sum_mul_howardIntAdjointT
    (c : Bool) (u : Fin 64 → ℕ) (v : Fin 64 → ℤ) :
    (∑ j : Fin 64, (howardIntForwardG c u j : ℤ) * v j) =
      ∑ i : Fin 64, (u i : ℤ) * howardIntAdjointT c v i := by
  have hpush :
      (∑ j : Fin 64, (howardIntPushM c u j : ℤ) * v j) =
        ∑ i : Fin 64, (u i : ℤ) * v (contextShift c i) := by
    simp only [howardIntPushM_def, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hite : ∀ j : Fin 64,
        ((if contextShift c i = j then u i else 0 : ℕ) : ℤ) * v j =
          if contextShift c i = j then (u i : ℤ) * v j else 0 := by
      intro j
      split_ifs <;> simp
    simp_rw [hite]
    simp
  calc
    (∑ j : Fin 64, (howardIntForwardG c u j : ℤ) * v j)
      = (∑ j : Fin 64, 13 * ((u j : ℤ) * v j)) +
          7 * ∑ j : Fin 64, (howardIntPushM c u j : ℤ) * v j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [howardIntForwardG_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
    _ = (∑ i : Fin 64, 13 * ((u i : ℤ) * v i)) +
          7 * ∑ i : Fin 64, (u i : ℤ) * v (contextShift c i) := by
        rw [hpush]
    _ = ∑ i : Fin 64, (u i : ℤ) * howardIntAdjointT c v i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [howardIntAdjointT_def]
        ring

/-- Monotonicity of the single-step integer adjoint $T_c$. -/
theorem howardIntAdjointT_mono (c : Bool) {v v' : Fin 64 → ℤ}
    (h : ∀ i : Fin 64, v i ≤ v' i) (i : Fin 64) :
    howardIntAdjointT c v i ≤ howardIntAdjointT c v' i := by
  rw [howardIntAdjointT_def, howardIntAdjointT_def]
  have h1 := h i
  have h2 := h (contextShift c i)
  omega

/-- Constant-vector scaling $T_c(k \mathbf{1}) = 20 k \mathbf{1}$ for the integer adjoint step. -/
@[simp]
theorem howardIntAdjointT_const (c : Bool) (k : ℤ) (i : Fin 64) :
    howardIntAdjointT c (fun _ ↦ k) i = 20 * k := by
  rw [howardIntAdjointT_def]
  ring

/-- Exact integer reference numerator vector $q^{\mathrm{int}}(s) \in \mathbb{N}^{64}$ for a binary
window word $s \in \{0,1\}^*$, defined recursively from the all-ones vector $\mathbf{1}$ by
applying $G_c$ from right to left. -/
def howardRefNumerator : List Bool → (Fin 64 → ℕ)
  | [] => fun _ ↦ 1
  | c :: s => howardIntForwardG c (howardRefNumerator s)

@[simp, grind =]
theorem howardRefNumerator_nil (i : Fin 64) :
    howardRefNumerator [] i = 1 := by
  rfl

@[simp, grind =]
theorem howardRefNumerator_cons (c : Bool) (s : List Bool) (i : Fin 64) :
    howardRefNumerator (c :: s) i = howardIntForwardG c (howardRefNumerator s) i := by
  rfl

/-- Exact total mass identity $\sum_{i=0}^{63} q^{\mathrm{int}}(s)_i = 64 \cdot 20^{|s|}$. -/
theorem sum_howardRefNumerator (s : List Bool) :
    (∑ i : Fin 64, howardRefNumerator s i) = 64 * 20 ^ s.length := by
  induction s with
  | nil => simp
  | cons c s ih =>
    change (∑ i : Fin 64, howardIntForwardG c (howardRefNumerator s) i) = 64 * 20 ^ (s.length + 1)
    rw [sum_howardIntForwardG, ih, pow_succ]
    ring

/-- Pointwise Retention Lower Bound: every coordinate of $q^{\mathrm{int}}(s)$ is at least
$13^{|s|}$. -/
theorem pow_thirteen_le_howardRefNumerator (s : List Bool) (i : Fin 64) :
    13 ^ s.length ≤ howardRefNumerator s i := by
  induction s generalizing i with
  | nil => simp
  | cons c s ih =>
    simp only [List.length_cons, pow_succ', howardRefNumerator_cons, howardIntForwardG_def]
    have h1 : 13 * 13 ^ s.length ≤ 13 * howardRefNumerator s i :=
      Nat.mul_le_mul_left 13 (ih i)
    omega

/-- Every coordinate of the integer reference numerator $q^{\mathrm{int}}(s)$ is strictly
positive. -/
theorem howardRefNumerator_pos (s : List Bool) (i : Fin 64) :
    0 < howardRefNumerator s i :=
  lt_of_lt_of_le (by positivity) (pow_thirteen_le_howardRefNumerator s i)

/-- Every coordinate of $q^{\mathrm{int}}(s)$ is bounded above by the total mass
$64 \cdot 20^{|s|}$. -/
theorem howardRefNumerator_le_mul_pow (s : List Bool) (i : Fin 64) :
    howardRefNumerator s i ≤ 64 * 20 ^ s.length := by
  rw [← sum_howardRefNumerator s]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- For window lengths $|s| \le 28$, every coordinate of $q^{\mathrm{int}}(s)$ satisfies
$q^{\mathrm{int}}(s)_i < 2^{144}$, placing it inside the domain of the 144-bit affine logarithm
enclosure. -/
theorem howardRefNumerator_lt_two_pow_144 {s : List Bool} (hs : s.length ≤ 28) (i : Fin 64) :
    howardRefNumerator s i < 2 ^ 144 := by
  have h1 : howardRefNumerator s i ≤ 64 * 20 ^ s.length := howardRefNumerator_le_mul_pow s i
  have h2 : 64 * 20 ^ s.length ≤ 64 * 20 ^ 28 :=
    Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) hs)
  have h3 : 64 * 20 ^ 28 < 2 ^ 144 := by decide
  omega

/-- For window lengths $|s| \le 28$, every coordinate of the forward vector
$t = G_c q^{\mathrm{int}}(s)$ satisfies $t_i < 2^{144}$. -/
theorem howardIntForwardG_howardRefNumerator_lt_two_pow_144
    {s : List Bool} (hs : s.length ≤ 28) (c : Bool) (i : Fin 64) :
    howardIntForwardG c (howardRefNumerator s) i < 2 ^ 144 := by
  have h1 : howardRefNumerator (c :: s) i ≤ 64 * 20 ^ (c :: s).length :=
    howardRefNumerator_le_mul_pow (c :: s) i
  simp only [howardRefNumerator_cons, List.length_cons] at h1
  have h2 : 64 * 20 ^ (s.length + 1) ≤ 64 * 20 ^ 29 :=
    Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : 64 * 20 ^ 29 < 2 ^ 144 := by decide
  omega

/-- Iterated integer word adjoint $T_s = T_{s_m} \cdots T_{s_1}$ on $\mathbb{Z}^{64}$, applying
$T_{s_1}$ first and $T_{s_m}$ last. -/
def howardWordAdjoint : List Bool → (Fin 64 → ℤ) → (Fin 64 → ℤ)
  | [], v => v
  | c :: s, v => howardWordAdjoint s (howardIntAdjointT c v)

@[simp, grind =]
theorem howardWordAdjoint_nil (v : Fin 64 → ℤ) :
    howardWordAdjoint [] v = v := by
  rfl

@[simp, grind =]
theorem howardWordAdjoint_cons (c : Bool) (s : List Bool) (v : Fin 64 → ℤ) :
    howardWordAdjoint (c :: s) v = howardWordAdjoint s (howardIntAdjointT c v) := by
  rfl

/-- Coordinatewise monotonicity of the iterated word adjoint $T_s$: if $v \le v'$ coordinatewise,
then $T_s v \le T_s v'$ coordinatewise. -/
theorem howardWordAdjoint_mono (s : List Bool) {v v' : Fin 64 → ℤ}
    (h : ∀ i : Fin 64, v i ≤ v' i) (i : Fin 64) :
    howardWordAdjoint s v i ≤ howardWordAdjoint s v' i := by
  induction s generalizing v v' i with
  | nil => exact h i
  | cons c s ih =>
    simp only [howardWordAdjoint_cons]
    exact ih (howardIntAdjointT_mono c h) i

/-- Constant-vector scaling $T_s(k \mathbf{1}) = 20^{|s|} k \mathbf{1}$ for the iterated word
adjoint. -/
theorem howardWordAdjoint_const (s : List Bool) (k : ℤ) (i : Fin 64) :
    howardWordAdjoint s (fun _ ↦ k) i = (20 ^ s.length : ℤ) * k := by
  induction s generalizing k i with
  | nil => simp
  | cons c s ih =>
    simp only [howardWordAdjoint_cons, List.length_cons]
    have hfun : howardIntAdjointT c (fun _ ↦ k) = fun _ ↦ 20 * k := by
      ext j
      exact howardIntAdjointT_const c k j
    rw [hfun, ih (20 * k) i, pow_succ]
    ring

/-! ### Integer Bellman gradient, threshold, and window transitions -/

/-- Exact integer gradient majorant $a_i(s, c)$ for window word $s \in \{0,1\}^*$, prepended bit
$c \in \mathrm{Bool}$, and context coordinate $i \in \mathrm{Fin}\,64$:
$$a_i = E + 7 N_{i,c} U_2 + D\bigl(13 u(t_i) + 7 u(t_{\sigma_c(i)})
  - 13 \ell(q^{\mathrm{int}}_i) - 7 \ell(v_{i \bmod 32}) - 20 L_{20}\bigr).$$ -/
def howardGradientInt (s : List Bool) (c : Bool) (i : Fin 64) : ℤ :=
  let q := howardRefNumerator s
  let t := howardIntForwardG c q
  let vMod := q ⟨i.val % 32, by omega⟩ + q ⟨i.val % 32 + 32, by omega⟩
  (howardBiasE : ℤ) + 7 * (howardCodeNumerator i c : ℤ) * (howardLog2UpperU2 : ℤ) +
    (howardDenomD : ℤ) *
      (13 * howardLogUpper (t i) + 7 * howardLogUpper (t (contextShift c i)) -
        13 * howardLogLower (q i) - 7 * howardLogLower vMod - 20 * (howardLog20LowerL20 : ℤ))

theorem howardGradientInt_def (s : List Bool) (c : Bool) (i : Fin 64) :
    howardGradientInt s c i =
      (howardBiasE : ℤ) + 7 * (howardCodeNumerator i c : ℤ) * (howardLog2UpperU2 : ℤ) +
        (howardDenomD : ℤ) *
          (13 * howardLogUpper (howardIntForwardG c (howardRefNumerator s) i) +
            7 * howardLogUpper (howardIntForwardG c (howardRefNumerator s) (contextShift c i)) -
            13 * howardLogLower (howardRefNumerator s i) -
            7 * howardLogLower
              (howardRefNumerator s ⟨i.val % 32, by omega⟩ +
                howardRefNumerator s ⟨i.val % 32 + 32, by omega⟩) -
            20 * (howardLog20LowerL20 : ℤ)) := by
  rfl

/-- Signed integer potential increment $\Delta(H, H') = 80(H' - H) - 7P$. -/
def howardDeltaInt (H H' : ℤ) : ℤ :=
  80 * (H' - H) - 7 * (howardPotentialScaleP : ℤ)

theorem howardDeltaInt_def (H H' : ℤ) :
    howardDeltaInt H H' = 80 * (H' - H) - 7 * (howardPotentialScaleP : ℤ) := by
  rfl

/-- Exact integer Bellman threshold $b(H, H') = E - 2^{37}(\Delta(H, H') U_2 + 3 \cdot 2^{23})$. -/
def howardThresholdInt (H H' : ℤ) : ℤ :=
  (howardBiasE : ℤ) -
    (2 ^ 37 : ℤ) * (howardDeltaInt H H' * (howardLog2UpperU2 : ℤ) + 3 * (2 ^ 23 : ℤ))

theorem howardThresholdInt_def (H H' : ℤ) :
    howardThresholdInt H H' =
      (howardBiasE : ℤ) -
        (2 ^ 37 : ℤ) * (howardDeltaInt H H' * (howardLog2UpperU2 : ℤ) + 3 * (2 ^ 23 : ℤ)) := by
  rfl

/-- Length-$m$ zero-padded prefix window $\tau_m(x) \in \{0,1\}^m$ of a binary word
$x \in \{0,1\}^*$, obtained by appending $m$ zeros (`false`) and taking the first $m$ bits. -/
def windowTakePad (m : ℕ) (x : List Bool) : List.Vector Bool m :=
  ⟨(x ++ List.replicate m false).take m, by simp⟩

theorem windowTakePad_def (m : ℕ) (x : List Bool) :
    windowTakePad m x = ⟨(x ++ List.replicate m false).take m, by simp⟩ := by
  rfl

@[simp, grind =]
theorem toList_windowTakePad (m : ℕ) (x : List Bool) :
    (windowTakePad m x).1 = (x ++ List.replicate m false).take m := by
  rfl

/-- Successor window $s^+(s, c) = \tau_m(c :: s) = (c, s_1, \dots, s_{m-1}) \in \{0,1\}^m$ obtained
by prepending $c$ and dropping the oldest bit. -/
def windowSucc {m : ℕ} (s : List.Vector Bool m) (c : Bool) : List.Vector Bool m :=
  windowTakePad m (c :: s.1)

theorem windowSucc_def {m : ℕ} (s : List.Vector Bool m) (c : Bool) :
    windowSucc s c = windowTakePad m (c :: s.1) := by
  rfl

/-- Window compatibility law $\tau_m(c :: x) = s^+(\tau_m(x), c)$: prepending a bit $c$ to any word
$x$ induces the successor transition on its zero-padded length-$m$ prefix window. -/
theorem windowTakePad_cons (m : ℕ) (c : Bool) (x : List Bool) :
    windowTakePad m (c :: x) = windowSucc (windowTakePad m x) c := by
  cases m with
  | zero =>
    exact Subsingleton.elim _ _
  | succ m =>
    apply Subtype.ext
    simp only [windowSucc, windowTakePad, List.cons_append, List.take_succ_cons,
      List.cons.injEq, true_and]
    have hlen : m ≤ ((x ++ List.replicate (m + 1) false).take (m + 1)).length := by
      simp
    rw [List.take_append_of_le_length hlen, List.take_take, Nat.min_eq_left (Nat.le_succ m)]

/-- Exhaustive integer Bellman check predicate at window length $m$:
$(T_s a(s, c))_i \le 20^m b(H(s), H(s^+(s, c)))$. -/
def howardIntegerCheck {m : ℕ} (H : List.Vector Bool m → ℕ)
    (s : List.Vector Bool m) (c : Bool) (i : Fin 64) : Prop :=
  howardWordAdjoint s.1 (howardGradientInt s.1 c) i ≤
    (20 ^ m : ℤ) * howardThresholdInt (H s : ℤ) (H (windowSucc s c) : ℤ)

theorem howardIntegerCheck_def {m : ℕ} (H : List.Vector Bool m → ℕ)
    (s : List.Vector Bool m) (c : Bool) (i : Fin 64) :
    howardIntegerCheck H s c i =
      (howardWordAdjoint s.1 (howardGradientInt s.1 c) i ≤
        (20 ^ m : ℤ) * howardThresholdInt (H s : ℤ) (H (windowSucc s c) : ℤ)) := by
  rfl

@[simp, grind =]
theorem howardIntegerCheck_iff {m : ℕ} (H : List.Vector Bool m → ℕ)
    (s : List.Vector Bool m) (c : Bool) (i : Fin 64) :
    howardIntegerCheck H s c i ↔
      howardWordAdjoint s.1 (howardGradientInt s.1 c) i ≤
        (20 ^ m : ℤ) * howardThresholdInt (H s : ℤ) (H (windowSucc s c) : ℤ) :=
  Iff.rfl

/-! ### Under standard Lean axioms arithmetic bounds and hypothesis-sharpness counterexamples -/

/-- For 16-bit potential values $0 \le H, H' < 65536$, the signed potential increment satisfies
$-2^{23} \le \Delta(H, H')$. -/
theorem neg_two_pow_23_le_howardDeltaInt {H H' : ℤ}
    (hH0 : 0 ≤ H) (hH : H < 65536) (hH'0 : 0 ≤ H') (hH' : H' < 65536) :
    -(2 ^ 23 : ℤ) ≤ howardDeltaInt H H' := by
  rw [howardDeltaInt_def, howardPotentialScaleP_def]
  omega

/-- For 16-bit potential values $0 \le H, H' < 65536$, the integer threshold $b(H, H')$ is
nonnegative. -/
theorem howardThresholdInt_nonneg {H H' : ℤ}
    (hH0 : 0 ≤ H) (hH : H < 65536) (hH'0 : 0 ≤ H') (hH' : H' < 65536) :
    0 ≤ howardThresholdInt H H' := by
  rw [howardThresholdInt_def, howardDeltaInt_def, howardBiasE_def, howardPotentialScaleP_def,
    howardLog2UpperU2_def]
  omega

/-- For 16-bit potential values $0 \le H, H' < 65536$, the integer threshold satisfies
$b(H, H') < 2^{113}$, ensuring that $20^m b(H, H') < 2^{255}$ for all $m \le 28$. -/
theorem howardThresholdInt_lt_two_pow_113 {H H' : ℤ}
    (hH0 : 0 ≤ H) (hH : H < 65536) (hH'0 : 0 ≤ H') (hH' : H' < 65536) :
    howardThresholdInt H H' < 2 ^ 113 := by
  rw [howardThresholdInt_def, howardDeltaInt_def, howardBiasE_def, howardPotentialScaleP_def,
    howardLog2UpperU2_def]
  omega

/-- **Hypothesis-sharpness counterexample 1 (necessity of positive window length $m > 0$)**:
At window length $m = 0$, no potential $H : \{0,1\}^0 \to \mathbb{N}$ satisfies the integer Bellman
check `howardIntegerCheck` across all actions and coordinates. Specifically, at the empty window
$s = \mathrm{nil}$, prepended bit $c = \mathrm{true}$, and coordinate $i = 0$, the constant
potential increment vanishes ($\Delta = -7P$) and the single-step gradient
$a_0(\mathrm{nil}, \mathrm{true})$ strictly exceeds the threshold
$b(H(\mathrm{nil}), H(\mathrm{nil}))$. -/
theorem not_howardIntegerCheck_const_windowZero (H : List.Vector Bool 0 → ℕ) :
    ¬ ∀ (s : List.Vector Bool 0) (c : Bool) (i : Fin 64), howardIntegerCheck H s c i := by
  intro hall
  have h0 := hall List.Vector.nil true 0
  rw [howardIntegerCheck_iff] at h0
  have hsucc : windowSucc List.Vector.nil true = List.Vector.nil :=
    Subsingleton.elim _ _
  rw [hsucc] at h0
  have hthresh :
      howardThresholdInt (H List.Vector.nil : ℤ) (H List.Vector.nil : ℤ) =
        howardThresholdInt 0 0 := by
    simp [howardThresholdInt_def, howardDeltaInt_def]
  rw [hthresh] at h0
  change howardGradientInt [] true 0 ≤ (20 ^ 0 : ℤ) * howardThresholdInt 0 0 at h0
  have hG0 : howardIntForwardG true (howardRefNumerator []) 0 = 13 := by
    rw [howardIntForwardG_def, howardIntPushM_eq_ite]
    decide
  have hG1 : howardIntForwardG true (howardRefNumerator []) (contextShift true 0) = 27 := by
    rw [howardIntForwardG_def, howardIntPushM_eq_ite]
    decide
  rw [howardGradientInt_def, hG0, hG1] at h0
  revert h0
  decide

/-- **Hypothesis-sharpness counterexample 2 (necessity of the 16-bit potential upper bound
$H' < 65536$)**:
If the upper bound $H' < 65536$ is omitted while retaining $0 \le H < 65536$ and $0 \le H'$, the
integer threshold $b(H, H')$ can become strictly negative (violating the unsigned 256-bit lane
precondition $0 \le b(H, H')$). -/
theorem exists_howardThresholdInt_neg_of_unbounded :
    ∃ H H' : ℤ, 0 ≤ H ∧ H < 65536 ∧ 0 ≤ H' ∧ howardThresholdInt H H' < 0 := by
  refine ⟨0, 2 ^ 30, by decide, by decide, by decide, ?_⟩
  decide

/-! ### Stationary de Bruijn fixed points, exact window-zero slack maximum, and window-26
certificates -/

/-- Stationary fixed-point law $s^+(c^m, c) = c^m$ for the length-$m$ constant window
$\mathrm{replicate}\,m\,c \in \{0, 1\}^m$. -/
@[simp, grind =]
theorem windowSucc_replicate (m : ℕ) (c : Bool) :
    windowSucc (List.Vector.replicate m c) c = List.Vector.replicate m c := by
  apply Subtype.ext
  simp only [windowSucc, windowTakePad]
  change ((c :: List.replicate m c) ++ List.replicate m false).take m = List.replicate m c
  rw [← List.replicate_succ, List.take_append_of_le_length (by simp), List.take_replicate,
    Nat.min_eq_left (Nat.le_succ m)]

/-- At any stationary fixed point $(c^m, c)$ of the de Bruijn shift, the integer Bellman check
`howardIntegerCheck H (List.Vector.replicate m c) c i` is independent of the potential $H$ and
equivalent to the zero-potential check at $(c^m, c)$. -/
theorem howardIntegerCheck_replicate_iff {m : ℕ} (H : List.Vector Bool m → ℕ)
    (c : Bool) (i : Fin 64) :
    howardIntegerCheck H (List.Vector.replicate m c) c i ↔
      howardIntegerCheck (fun _ ↦ 0) (List.Vector.replicate m c) c i := by
  simp [howardIntegerCheck_iff, windowSucc_replicate, howardThresholdInt_def,
    howardDeltaInt_def]

/-- Exact maximum integer gradient slack
$\max_{c \in \{0,1\},\, i \in \mathrm{Fin}\,64} (a_i(\mathrm{nil}, c) - E) =
302{,}694{,}478{,}472{,}537{,}569{,}625{,}672{,}483{,}824$ at window length $m = 0$. -/
def howardWindowZeroMaxSlack : ℤ :=
  302694478472537569625672483824

theorem howardWindowZeroMaxSlack_def :
    howardWindowZeroMaxSlack = 302694478472537569625672483824 := by
  rfl

private def howardIntForwardGNilFast (c : Bool) (j : Fin 64) : ℕ :=
  if j.val % 2 = c.toNat then 27 else 13

private lemma howardIntForwardG_howardRefNumerator_nil_eq (c : Bool) (j : Fin 64) :
    howardIntForwardG c (howardRefNumerator []) j = howardIntForwardGNilFast c j := by
  rw [howardIntForwardG_def, howardIntPushM_eq_ite, howardIntForwardGNilFast]
  split_ifs <;> rfl

/-- Universal window-zero slack bound: for every prepended bit $c \in \mathrm{Bool}$ and context
coordinate $i \in \mathrm{Fin}\,64$,
$$a_i(\mathrm{nil}, c) - E \le \mathrm{howardWindowZeroMaxSlack}.$$ -/
theorem howardGradientInt_nil_sub_howardBiasE_le (c : Bool) (i : Fin 64) :
    howardGradientInt [] c i - (howardBiasE : ℤ) ≤ howardWindowZeroMaxSlack := by
  rw [howardGradientInt_def, howardIntForwardG_howardRefNumerator_nil_eq,
    howardIntForwardG_howardRefNumerator_nil_eq]
  revert c i
  decide

/-- Exact attainment of the window-zero maximum slack at $c = \mathrm{true}$ and coordinate
$i = 17$:
$$a_{17}(\mathrm{nil}, \mathrm{true}) - E = \mathrm{howardWindowZeroMaxSlack}.$$ -/
theorem howardGradientInt_nil_true_seventeen_sub_howardBiasE :
    howardGradientInt [] true 17 - (howardBiasE : ℤ) = howardWindowZeroMaxSlack := by
  rw [howardGradientInt_def, howardIntForwardG_howardRefNumerator_nil_eq,
    howardIntForwardG_howardRefNumerator_nil_eq]
  decide

/-- A 16-bit quantized potential $H : \{0, 1\}^{26} \to \mathbb{N}$ is a valid window-26 Howard
integer potential if every value satisfies $H(s) < 65536$ and all
$2^{26} \cdot 2 \cdot 64 = 2^{33} = 8{,}589{,}934{,}592$ scalar integer Bellman inequalities
`howardIntegerCheck H s c i` hold. -/
def IsHoward26Potential (H : List.Vector Bool 26 → ℕ) : Prop :=
  (∀ s : List.Vector Bool 26, H s < 65536) ∧
    ∀ (s : List.Vector Bool 26) (c : Bool) (i : Fin 64), howardIntegerCheck H s c i

theorem isHoward26Potential_def (H : List.Vector Bool 26 → ℕ) :
    IsHoward26Potential H =
      ((∀ s : List.Vector Bool 26, H s < 65536) ∧
        ∀ (s : List.Vector Bool 26) (c : Bool) (i : Fin 64), howardIntegerCheck H s c i) := by
  rfl

@[grind =]
theorem isHoward26Potential_iff (H : List.Vector Bool 26 → ℕ) :
    IsHoward26Potential H ↔
      (∀ s : List.Vector Bool 26, H s < 65536) ∧
        ∀ (s : List.Vector Bool 26) (c : Bool) (i : Fin 64), howardIntegerCheck H s c i :=
  Iff.rfl

/-- Every value of a potential $H$ satisfying `IsHoward26Potential H` is strictly less than
$P = 65536$. -/
theorem IsHoward26Potential.lt {H : List.Vector Bool 26 → ℕ} (hH : IsHoward26Potential H)
    (s : List.Vector Bool 26) :
    H s < 65536 :=
  hH.1 s

/-- Every potential $H$ satisfying `IsHoward26Potential H` obeys the integer Bellman inequality
`howardIntegerCheck H s c i` across all $s \in \{0, 1\}^{26}$, $c \in \mathrm{Bool}$, and
$i \in \mathrm{Fin}\,64$. -/
theorem IsHoward26Potential.check {H : List.Vector Bool 26 → ℕ} (hH : IsHoward26Potential H)
    (s : List.Vector Bool 26) (c : Bool) (i : Fin 64) :
    howardIntegerCheck H s c i :=
  hH.2 s c i

end PaperLib.InformationTheory
