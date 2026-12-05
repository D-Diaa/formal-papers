module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedEmVerify

/-!
# Verified Sign-Change Table A for Hardy's $Z$-Function ($13.5 < t < 1158.889$)

This module certifies 779 distinct zeros of Hardy's $Z$-function in the open interval
$(27/2, 1158889/1000)$ by kernel-checked sign evaluations (`FixedEmVerify` and
`FixedAfeVerify`) and the intermediate value theorem on `continuous_hardyZ`.

## Main Results
- `Nat.ExplicitPrimeAbundancy.tableA_hardyZ_zeros`:
  existence of 779 distinct zeros of `hardyZ` in `(27 / 2, 1158889 / 1000)`.
-/

@[expose] public section

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

private def HasHardyZZeros (a b : ℝ) (n : ℕ) : Prop :=
  a ≤ b ∧ ∃ zs : Finset ℝ, zs.card = n ∧ ∀ t ∈ zs, a < t ∧ t < b ∧ hardyZ t = 0

private lemma hardyZ_zero_of_sign_change {a b : ℝ} {ba bb : Bool} (hab : a < b)
    (ha : if ba then 0 < hardyZ a else hardyZ a < 0)
    (hb : if bb then 0 < hardyZ b else hardyZ b < 0) (hne : ba ≠ bb) :
    HasHardyZZeros a b 1 := by
  have hcont : ContinuousOn hardyZ (Set.Icc a b) := continuous_hardyZ.continuousOn
  have hex : ∃ t : ℝ, a < t ∧ t < b ∧ hardyZ t = 0 := by
    cases ba <;> cases bb
    · exact absurd rfl hne
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha hb
      obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
      exact ⟨t, lt_of_le_of_ne ht_mem.1 fun h ↦ by linarith [h ▸ ht0],
        lt_of_le_of_ne ht_mem.2 fun h ↦ by linarith [h ▸ ht0], ht0⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha hb
      obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
      exact ⟨t, lt_of_le_of_ne ht_mem.1 fun h ↦ by linarith [h ▸ ht0],
        lt_of_le_of_ne ht_mem.2 fun h ↦ by linarith [h ▸ ht0], ht0⟩
    · exact absurd rfl hne
  obtain ⟨t, hta, htb, ht0⟩ := hex
  exact ⟨hab.le, {t}, Finset.card_singleton t, fun u hu ↦ by
    rw [Finset.mem_singleton.mp hu]; exact ⟨hta, htb, ht0⟩⟩

private lemma merge_zero_sets {a b c : ℝ} {n1 n2 : ℕ}
    (h1 : HasHardyZZeros a b n1) (h2 : HasHardyZZeros b c n2) :
    HasHardyZZeros a c (n1 + n2) := by
  classical
  obtain ⟨hab, z1, hc1, hp1⟩ := h1
  obtain ⟨hbc, z2, hc2, hp2⟩ := h2
  have hdisj : Disjoint z1 z2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    linarith [(hp1 t ht1).2.1, (hp2 t ht2).1]
  refine ⟨hab.trans hbc, z1 ∪ z2, by rw [Finset.card_union_of_disjoint hdisj, hc1, hc2],
    fun t ht ↦ ?_⟩
  rcases Finset.mem_union.mp ht with ht1 | ht2
  · have h := hp1 t ht1; exact ⟨h.1, lt_of_lt_of_le h.2.1 hbc, h.2.2⟩
  · have h := hp2 t ht2; exact ⟨lt_of_le_of_lt hab h.1, h.2.1, h.2.2⟩

private lemma beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b := by
  simpa [Nat.beq_eq] using h

private lemma blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  simpa [Nat.blt_eq] using h

private lemma bne_bool_true {a b : Bool} (h : (a != b) = true) : a ≠ b := by
  cases a <;> cases b <;> simp_all

private def checkAfeChainAux (prevM : ℕ) (prevB : Bool) (hi : ℕ) :
    List (ℕ × ℕ × Bool × ℕ) → Bool
  | [] => Nat.beq prevM hi
  | (m, _, b, _) :: rest =>
    match Nat.blt prevM m with
    | false => false
    | true =>
      match prevB != b with
      | false => false
      | true => checkAfeChainAux m b hi rest

private def checkAfeChain (lo hi n : ℕ) : List (ℕ × ℕ × Bool × ℕ) → Bool
  | [] => false
  | (m0, _, b0, _) :: rest =>
    match Nat.beq m0 lo with
    | false => false
    | true =>
      match Nat.beq rest.length n with
      | false => false
      | true => checkAfeChainAux m0 b0 hi rest

private lemma zeros_of_afe_chain : ∀ (rest : List (ℕ × ℕ × Bool × ℕ)) (m0 N0 : ℕ) (b0 : Bool)
    (s0 hi : ℕ), checkAfeChainAux m0 b0 hi rest = true →
    (∀ p ∈ (m0, N0, b0, s0) :: rest,
      if p.2.2.1 then 0 < hardyZ ((p.1 : ℝ) / 1000) else hardyZ ((p.1 : ℝ) / 1000) < 0) →
    HasHardyZZeros ((m0 : ℝ) / 1000) ((hi : ℝ) / 1000) rest.length
  | [], m0, _, _, _, hi, hch, _ => by
    have heq : m0 = hi := beq_true hch
    subst heq
    exact ⟨le_refl _, ∅, Finset.card_empty, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | (m1, N1, b1, s1) :: tail, m0, N0, b0, s0, hi, hch, hsigns => by
    dsimp only [checkAfeChainAux] at hch
    cases hlt : Nat.blt m0 m1 with
    | false => rw [hlt] at hch; cases hch
    | true =>
      rw [hlt] at hch
      cases hne : (b0 != b1) with
      | false => rw [hne] at hch; cases hch
      | true =>
        rw [hne] at hch
        have hm01 : ((m0 : ℝ) / 1000) < ((m1 : ℝ) / 1000) := by
          have := blt_true hlt
          exact div_lt_div_of_pos_right (by exact_mod_cast this) (by norm_num)
        have h0 := hsigns (m0, N0, b0, s0) List.mem_cons_self
        have h1 := hsigns (m1, N1, b1, s1) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hstep := hardyZ_zero_of_sign_change hm01 h0 h1 (bne_bool_true hne)
        have hrest := zeros_of_afe_chain tail m1 N1 b1 s1 hi hch
          (fun p hp ↦ hsigns p (List.mem_cons_of_mem _ hp))
        have hmerge := merge_zero_sets hstep hrest
        simpa [Nat.add_comm] using hmerge

private lemma zeros_of_afe_chunk {lo hi n : ℕ} {pts : List (ℕ × ℕ × Bool × ℕ)}
    (hchain : checkAfeChain lo hi n pts = true) (hok : checkAfeChunk pts = true) :
    HasHardyZZeros ((lo : ℝ) / 1000) ((hi : ℝ) / 1000) n := by
  cases pts with
  | nil => cases hchain
  | cons p rest =>
    rcases p with ⟨m0, N0, b0, s0⟩
    dsimp only [checkAfeChain] at hchain
    cases heq : Nat.beq m0 lo with
    | false => rw [heq] at hchain; cases hchain
    | true =>
      rw [heq] at hchain
      cases hlen : Nat.beq rest.length n with
      | false => rw [hlen] at hchain; cases hchain
      | true =>
        rw [hlen] at hchain
        have h1 : m0 = lo := beq_true heq
        have h2 : rest.length = n := beq_true hlen
        subst h1; subst h2
        exact zeros_of_afe_chain rest m0 N0 b0 s0 hi hchain
          (hardyZ_sign_of_checkAfeChunk _ hok)

private def checkEmChainAux (prevM : ℕ) (prevB : Bool) (hi : ℕ) :
    List (ℕ × ℕ × Bool) → Bool
  | [] => Nat.beq prevM hi
  | (m, _, b) :: rest =>
    match Nat.blt prevM m with
    | false => false
    | true =>
      match prevB != b with
      | false => false
      | true => checkEmChainAux m b hi rest

private def checkEmChain (lo hi n : ℕ) : List (ℕ × ℕ × Bool) → Bool
  | [] => false
  | (m0, _, b0) :: rest =>
    match Nat.beq m0 lo with
    | false => false
    | true =>
      match Nat.beq rest.length n with
      | false => false
      | true => checkEmChainAux m0 b0 hi rest

private lemma zeros_of_em_chain : ∀ (rest : List (ℕ × ℕ × Bool)) (m0 N0 : ℕ) (b0 : Bool)
    (hi : ℕ), checkEmChainAux m0 b0 hi rest = true →
    (∀ p ∈ (m0, N0, b0) :: rest,
      if p.2.2 then 0 < hardyZ ((p.1 : ℝ) / 1000) else hardyZ ((p.1 : ℝ) / 1000) < 0) →
    HasHardyZZeros ((m0 : ℝ) / 1000) ((hi : ℝ) / 1000) rest.length
  | [], m0, _, _, hi, hch, _ => by
    have heq : m0 = hi := beq_true hch
    subst heq
    exact ⟨le_refl _, ∅, Finset.card_empty, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | (m1, N1, b1) :: tail, m0, N0, b0, hi, hch, hsigns => by
    dsimp only [checkEmChainAux] at hch
    cases hlt : Nat.blt m0 m1 with
    | false => rw [hlt] at hch; cases hch
    | true =>
      rw [hlt] at hch
      cases hne : (b0 != b1) with
      | false => rw [hne] at hch; cases hch
      | true =>
        rw [hne] at hch
        have hm01 : ((m0 : ℝ) / 1000) < ((m1 : ℝ) / 1000) := by
          have := blt_true hlt
          exact div_lt_div_of_pos_right (by exact_mod_cast this) (by norm_num)
        have h0 := hsigns (m0, N0, b0) List.mem_cons_self
        have h1 := hsigns (m1, N1, b1) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hstep := hardyZ_zero_of_sign_change hm01 h0 h1 (bne_bool_true hne)
        have hrest := zeros_of_em_chain tail m1 N1 b1 hi hch
          (fun p hp ↦ hsigns p (List.mem_cons_of_mem _ hp))
        have hmerge := merge_zero_sets hstep hrest
        simpa [Nat.add_comm] using hmerge

private lemma zeros_of_em_chunk {lo hi n : ℕ} {pts : List (ℕ × ℕ × Bool)}
    (hchain : checkEmChain lo hi n pts = true) (hok : checkEmChunk pts = true) :
    HasHardyZZeros ((lo : ℝ) / 1000) ((hi : ℝ) / 1000) n := by
  cases pts with
  | nil => cases hchain
  | cons p rest =>
    rcases p with ⟨m0, N0, b0⟩
    dsimp only [checkEmChain] at hchain
    cases heq : Nat.beq m0 lo with
    | false => rw [heq] at hchain; cases hchain
    | true =>
      rw [heq] at hchain
      cases hlen : Nat.beq rest.length n with
      | false => rw [hlen] at hchain; cases hchain
      | true =>
        rw [hlen] at hchain
        have h1 : m0 = lo := beq_true heq
        have h2 : rest.length = n := beq_true hlen
        subst h1; subst h2
        exact zeros_of_em_chain rest m0 N0 b0 hi hchain
          (hardyZ_sign_of_checkEmChunk _ hok)

/-! ### Euler–Maclaurin Chunk and Bridge Zero -/

private def emPts : List (ℕ × ℕ × Bool) := [
  (13500, 20, false), (17923, 20, true), (23016, 20, false), (27718, 20, true),
  (31680, 20, false), (35493, 20, true), (39252, 20, false), (42123, 20, true),
  (45666, 20, false), (48890, 20, true), (51532, 20, false), (54708, 20, true),
  (57752, 20, false), (60090, 20, true), (62972, 20, false), (65998, 20, true),
  (68313, 20, false), (70933, 20, true), (73704, 20, false), (76425, 20, true),
  (78351, 20, false), (81124, 20, true), (83823, 20, false), (86080, 20, true),
  (88117, 20, false), (90651, 20, true), (93464, 20, false), (95262, 25, true),
  (97499, 20, false)
]

private lemma emPts_ok : checkEmChunk emPts = true := rfl

private lemma zEm : HasHardyZZeros ((13500 : ℕ) / 1000) ((97499 : ℕ) / 1000) 28 :=
  zeros_of_em_chunk rfl emPts_ok

private lemma bridgeEm_ok : checkEmPoint 97499 20 false = true := rfl

private lemma bridgeAfe_ok : checkAfePoint 100074 15 true 10003 = true := rfl

private lemma zBridge : HasHardyZZeros ((97499 : ℕ) / 1000) ((100074 : ℕ) / 1000) 1 :=
  hardyZ_zero_of_sign_change (by norm_num)
    (hardyZ_sign_of_checkEmPoint bridgeEm_ok)
    (hardyZ_sign_of_checkAfePoint bridgeAfe_ok) (by decide)

/-! ### Rational-AFE Sign-Change Chunks (Table A) -/

private def afeA01 : List (ℕ × ℕ × Bool × ℕ) := [
  (100074, 15, true, 10003), (102401, 15, false, 10119), (104586, 15, true, 10226),
  (106394, 15, false, 10314), (108906, 15, true, 10435), (111452, 15, false, 10557),
  (113220, 15, true, 10640), (115273, 15, false, 10736), (117509, 15, true, 10840),
  (119951, 15, false, 10952), (122080, 15, true, 11048), (123667, 15, false, 11120),
  (126050, 15, true, 11227), (128445, 15, false, 11333), (130333, 15, true, 11416),
  (132293, 15, false, 11501), (134127, 15, true, 11581), (136436, 15, false, 11680),
  (138845, 15, true, 11783), (140430, 15, false, 11850), (142217, 15, true, 11925),
  (144556, 15, false, 12023), (146712, 15, true, 12112), (148607, 15, false, 12190),
  (150489, 15, true, 12267), (152185, 15, false, 12336)
]

private lemma afeA01_ok : checkAfeChunk afeA01 = true := rfl

private lemma zA01 : HasHardyZZeros ((100074 : ℕ) / 1000) ((152185 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA01_ok

private def afeA02 : List (ℕ × ℕ × Bool × ℕ) := [
  (152185, 15, false, 12336), (154569, 15, true, 12432), (156781, 15, false, 12521),
  (158224, 15, true, 12578), (160136, 15, false, 12654), (162110, 15, true, 12732),
  (164284, 15, false, 12817), (166278, 15, true, 12894), (168044, 15, false, 12963),
  (169544, 15, true, 13020), (171837, 15, false, 13108), (174016, 15, true, 13191),
  (175598, 15, false, 13251), (177409, 15, true, 13319), (179147, 15, false, 13384),
  (181176, 15, true, 13460), (183274, 15, false, 13537), (185237, 15, true, 13610),
  (186495, 15, false, 13656), (188432, 15, true, 13727), (190591, 15, false, 13805),
  (192553, 15, true, 13876), (194173, 15, false, 13934), (196071, 15, true, 14002),
  (197503, 15, false, 14053), (199640, 15, true, 14129)
]

private lemma afeA02_ok : checkAfeChunk afeA02 = true := rfl

private lemma zA02 : HasHardyZZeros ((152185 : ℕ) / 1000) ((199640 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA02_ok

private def afeA03 : List (ℕ × ℕ × Bool × ℕ) := [
  (199640, 15, true, 14129), (201818, 15, false, 14206), (203342, 15, true, 14259),
  (204852, 15, false, 14312), (206776, 15, true, 14379), (208741, 15, false, 14447),
  (210634, 15, true, 14513), (212437, 15, false, 14575), (213947, 15, true, 14626),
  (215439, 15, false, 14677), (217619, 15, true, 14751), (219727, 15, false, 14823),
  (221073, 15, true, 14868), (222848, 15, false, 14928), (224495, 15, true, 14983),
  (226324, 15, false, 15044), (228284, 15, true, 15109), (230198, 15, false, 15172),
  (231619, 15, true, 15219), (233011, 15, false, 15264), (235109, 15, true, 15333),
  (237085, 15, false, 15397), (238663, 15, true, 15448), (240302, 15, false, 15501),
  (241936, 15, true, 15554), (243509, 15, false, 15604)
]

private lemma afeA03_ok : checkAfeChunk afeA03 = true := rfl

private lemma zA03 : HasHardyZZeros ((199640 : ℕ) / 1000) ((243509 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA03_ok

private def afeA04 : List (ℕ × ℕ × Bool × ℕ) := [
  (243509, 15, false, 15604), (245604, 15, true, 15671), (247571, 15, false, 15734),
  (248838, 15, true, 15774), (250366, 15, false, 15822), (252145, 15, true, 15879),
  (254076, 15, false, 15939), (255843, 15, true, 15995), (257496, 15, false, 16046),
  (259179, 15, true, 16099), (260386, 15, false, 16136), (262328, 15, true, 16196),
  (264467, 15, false, 16262), (266034, 15, true, 16310), (267334, 15, false, 16350),
  (269049, 15, true, 16402), (270732, 15, false, 16453), (272477, 15, true, 16506),
  (274417, 15, false, 16565), (276020, 15, true, 16613), (277351, 15, false, 16653),
  (278789, 15, true, 16696), (280847, 15, false, 16758), (282801, 15, true, 16816),
  (284105, 15, false, 16855), (285752, 15, true, 16904)
]

private lemma afeA04_ok : checkAfeChunk afeA04 = true := rfl

private lemma zA04 : HasHardyZZeros ((243509 : ℕ) / 1000) ((285752 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA04_ok

private def afeA05 : List (ℕ × ℕ × Bool × ℕ) := [
  (285752, 15, true, 16904), (287290, 15, false, 16949), (288829, 15, true, 16994),
  (290713, 15, false, 17050), (292617, 15, true, 17106), (294192, 15, false, 17152),
  (295300, 15, true, 17184), (297017, 15, false, 17234), (298910, 15, true, 17289),
  (300654, 15, false, 17339), (302173, 15, true, 17383), (303781, 15, false, 17429),
  (305297, 15, true, 17472), (306623, 15, false, 17510), (308664, 15, true, 17568),
  (310585, 15, false, 17623), (311796, 15, true, 17657), (313284, 15, false, 17699),
  (314805, 15, true, 17742), (316605, 15, false, 17793), (318294, 15, true, 17840),
  (319891, 15, false, 17885), (321603, 15, true, 17933), (322872, 15, false, 17968),
  (324235, 15, true, 18006), (326153, 15, false, 18059)
]

private lemma afeA05_ok : checkAfeChunk afeA05 = true := rfl

private lemma zA05 : HasHardyZZeros ((285752 : ℕ) / 1000) ((326153 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA05_ok

private def afeA06 : List (ℕ × ℕ × Bool × ℕ) := [
  (326153, 15, false, 18059), (328080, 15, true, 18112), (329493, 15, false, 18151),
  (330790, 15, true, 18187), (332451, 15, false, 18233), (333928, 15, true, 18273),
  (335658, 15, false, 18320), (337516, 15, true, 18371), (339023, 15, false, 18412),
  (340450, 15, true, 18451), (341599, 15, false, 18482), (343489, 15, true, 18533),
  (345420, 15, false, 18585), (346810, 15, true, 18622), (348294, 15, false, 18662),
  (349862, 15, true, 18704), (351217, 15, false, 18740), (352764, 15, true, 18782),
  (354627, 15, false, 18831), (356471, 15, true, 18880), (357552, 15, false, 18909),
  (358938, 15, true, 18945), (360594, 15, false, 18989), (362310, 15, true, 19034),
  (363963, 15, false, 19077), (365474, 15, true, 19117)
]

private lemma afeA06_ok : checkAfeChunk afeA06 = true := rfl

private lemma zA06 : HasHardyZZeros ((326153 : ℕ) / 1000) ((365474 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA06_ok

private def afeA07 : List (ℕ × ℕ × Bool × ℕ) := [
  (365474, 15, true, 19117), (367014, 15, false, 19157), (368481, 15, true, 19195),
  (369564, 15, false, 19224), (371556, 15, true, 19275), (373423, 15, false, 19324),
  (374747, 15, true, 19358), (376075, 18, false, 19392), (377486, 15, true, 19428),
  (379155, 15, false, 19471), (380679, 15, true, 19510), (382464, 15, false, 19556),
  (384124, 15, true, 19599), (385409, 15, false, 19631), (386610, 15, true, 19662),
  (388116, 15, false, 19700), (390021, 15, true, 19748), (391811, 15, false, 19794),
  (392896, 15, true, 19821), (394505, 15, false, 19862), (395982, 15, true, 19899),
  (397227, 15, false, 19930), (398952, 15, true, 19973), (400820, 15, false, 20020),
  (402300, 15, true, 20057), (403549, 15, false, 20088)
]

private lemma afeA07_ok : checkAfeChunk afeA07 = true := rfl

private lemma zA07 : HasHardyZZeros ((365474 : ℕ) / 1000) ((403549 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA07_ok

private def afeA08 : List (ℕ × ℕ × Bool × ℕ) := [
  (403549, 15, false, 20088), (404730, 15, true, 20117), (406480, 15, false, 20161),
  (408196, 15, true, 20203), (409731, 15, false, 20241), (411243, 15, true, 20279),
  (412618, 15, false, 20313), (414053, 15, true, 20348), (415237, 18, false, 20377),
  (417068, 15, true, 20422), (418977, 15, false, 20468), (420253, 15, true, 20500),
  (421432, 15, false, 20528), (422897, 15, true, 20564), (424393, 15, false, 20600),
  (426139, 15, true, 20643), (427668, 15, false, 20680), (429118, 15, true, 20715),
  (430766, 15, false, 20754), (431762, 15, true, 20778), (433189, 15, false, 20813),
  (435025, 15, true, 20857), (436800, 15, false, 20899), (438102, 15, true, 20930),
  (439335, 15, false, 20960), (440801, 15, true, 20995)
]

private lemma afeA08_ok : checkAfeChunk afeA08 = true := rfl

private lemma zA08 : HasHardyZZeros ((403549 : ℕ) / 1000) ((440801 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA08_ok

private def afeA09 : List (ℕ × ℕ × Bool × ℕ) := [
  (440801, 15, true, 20995), (442294, 15, false, 21030), (443683, 15, true, 21063),
  (445463, 15, false, 21105), (447122, 15, true, 21145), (448295, 15, false, 21172),
  (449638, 15, true, 21204), (450829, 15, false, 21232), (452695, 15, true, 21276),
  (454431, 15, false, 21317), (455652, 15, true, 21346), (457116, 15, false, 21380),
  (458628, 15, true, 21415), (459801, 15, false, 21442), (461274, 15, true, 21477),
  (463061, 15, false, 21518), (464703, 15, true, 21556), (466076, 15, false, 21588),
  (467048, 15, true, 21611), (468592, 15, false, 21646), (470155, 15, true, 21683),
  (471786, 15, false, 21720), (473317, 15, true, 21755), (474718, 15, false, 21788),
  (476185, 15, true, 21821), (477422, 15, false, 21849)
]

private lemma afeA09_ok : checkAfeChunk afeA09 = true := rfl

private lemma zA09 : HasHardyZZeros ((440801 : ℕ) / 1000) ((477422 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA09_ok

private def afeA10 : List (ℕ × ℕ × Bool × ℕ) := [
  (477422, 15, false, 21849), (478552, 15, true, 21875), (480386, 15, false, 21917),
  (482282, 15, true, 21960), (483343, 15, false, 21985), (484695, 15, true, 22015),
  (486034, 15, false, 22046), (487547, 15, true, 22080), (489021, 15, false, 22113),
  (490530, 15, true, 22147), (492165, 15, false, 22184), (493636, 18, true, 22217),
  (494728, 15, false, 22242), (495948, 15, true, 22269), (497613, 15, false, 22307),
  (499359, 15, true, 22346), (500892, 15, false, 22380), (501940, 15, true, 22404),
  (503388, 15, false, 22436), (504912, 15, true, 22470), (505992, 15, false, 22494),
  (507749, 15, true, 22533), (509459, 15, false, 22571), (510848, 15, true, 22601),
  (512093, 15, false, 22629), (513198, 15, true, 22653)
]

private lemma afeA10_ok : checkAfeChunk afeA10 = true := rfl

private lemma zA10 : HasHardyZZeros ((477422 : ℕ) / 1000) ((513198 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA10_ok

private def afeA11 : List (ℕ × ℕ × Bool × ℕ) := [
  (513198, 15, true, 22653), (514640, 15, false, 22685), (516405, 15, true, 22724),
  (517912, 15, false, 22757), (519170, 15, true, 22785), (520745, 15, false, 22819),
  (521991, 15, true, 22847), (523284, 15, false, 22875), (524575, 15, true, 22903),
  (526349, 15, false, 22942), (528130, 18, true, 22981), (529176, 15, false, 23003),
  (530390, 15, true, 23030), (531778, 15, false, 23060), (533234, 15, true, 23091),
  (534722, 15, false, 23124), (536297, 15, true, 23158), (537749, 15, false, 23189),
  (539142, 15, true, 23219), (540422, 22, false, 23246), (541361, 15, true, 23267),
  (543209, 15, false, 23306), (544915, 15, true, 23343), (546255, 15, false, 23372),
  (547471, 15, true, 23398), (548793, 15, false, 23426)
]

private lemma afeA11_ok : checkAfeChunk afeA11 = true := rfl

private lemma zA11 : HasHardyZZeros ((513198 : ℕ) / 1000) ((548793 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA11_ok

private def afeA12 : List (ℕ × ℕ × Bool × ℕ) := [
  (548793, 15, false, 23426), (550234, 15, true, 23457), (551510, 15, false, 23484),
  (552993, 15, true, 23515), (554677, 15, false, 23551), (556235, 15, true, 23584),
  (557232, 18, false, 23605), (558528, 15, true, 23633), (559825, 15, false, 23660),
  (561400, 15, true, 23693), (563200, 15, false, 23731), (564333, 20, true, 23755),
  (565712, 15, false, 23784), (567164, 15, true, 23815), (568328, 15, false, 23839),
  (569544, 15, true, 23865), (571236, 15, false, 23900), (572958, 15, true, 23936),
  (574280, 15, false, 23964), (575451, 18, true, 23988), (576546, 15, false, 24011),
  (578069, 15, true, 24043), (579618, 15, false, 24075), (581042, 15, true, 24104),
  (582527, 15, false, 24135), (583899, 15, true, 24164)
]

private lemma afeA12_ok : checkAfeChunk afeA12 = true := rfl

private lemma zA12 : HasHardyZZeros ((548793 : ℕ) / 1000) ((583899 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA12_ok

private def afeA13 : List (ℕ × ℕ × Bool × ℕ) := [
  (583899, 15, true, 24164), (585202, 15, false, 24190), (586364, 15, true, 24214),
  (587581, 15, false, 24240), (589400, 15, true, 24277), (591087, 15, false, 24312),
  (592149, 15, true, 24334), (593343, 15, false, 24358), (594851, 15, true, 24389),
  (596045, 18, false, 24414), (597534, 15, true, 24444), (599019, 15, false, 24474),
  (600471, 15, true, 24504), (602042, 15, false, 24536), (603102, 15, true, 24558),
  (604170, 15, false, 24579), (605588, 15, true, 24608), (607297, 15, false, 24643),
  (608853, 15, true, 24674), (610114, 15, false, 24700), (611307, 15, true, 24724),
  (612687, 15, false, 24752), (614123, 15, true, 24781), (615137, 15, false, 24801),
  (616826, 15, true, 24835), (618595, 15, false, 24871)
]

private lemma afeA13_ok : checkAfeChunk afeA13 = true := rfl

private lemma zA13 : HasHardyZZeros ((583899 : ℕ) / 1000) ((618595 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA13_ok

private def afeA14 : List (ℕ × ℕ × Bool × ℕ) := [
  (618595, 15, false, 24871), (619729, 15, true, 24894), (620991, 15, false, 24919),
  (622075, 15, true, 24941), (623512, 15, false, 24970), (625145, 15, true, 25002),
  (626581, 15, false, 25031), (627797, 15, true, 25055), (629292, 15, false, 25085),
  (630640, 28, true, 25112), (631657, 15, false, 25132), (632952, 15, true, 25158),
  (634535, 15, false, 25189), (636273, 15, true, 25224), (637635, 20, false, 25251),
  (638477, 15, true, 25268), (639900, 15, false, 25296), (641320, 15, true, 25324),
  (642612, 15, false, 25349), (644135, 15, true, 25379), (645602, 15, false, 25408),
  (646984, 15, true, 25435), (648274, 15, false, 25461), (649492, 15, true, 25485),
  (650457, 20, false, 25504), (652159, 15, true, 25537)
]

private lemma afeA14_ok : checkAfeChunk afeA14 = true := rfl

private lemma zA14 : HasHardyZZeros ((618595 : ℕ) / 1000) ((652159 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA14_ok

private def afeA15 : List (ℕ × ℕ × Bool × ℕ) := [
  (652159, 15, true, 25537), (653943, 15, false, 25572), (655006, 15, true, 25593),
  (656337, 15, false, 25619), (657570, 15, true, 25643), (658920, 15, false, 25669),
  (660190, 15, true, 25694), (661586, 15, false, 25721), (663173, 15, true, 25752),
  (664739, 15, false, 25782), (665870, 15, true, 25804), (666863, 20, false, 25823),
  (668245, 15, true, 25850), (669650, 15, false, 25877), (671284, 15, true, 25909),
  (672722, 18, false, 25936), (673765, 15, true, 25956), (675248, 15, false, 25985),
  (676630, 15, true, 26012), (677544, 18, false, 26029), (678965, 15, true, 26056),
  (680711, 15, false, 26090), (682214, 15, true, 26119), (683308, 15, false, 26140),
  (684493, 15, true, 26162), (685627, 15, false, 26184)
]

private lemma afeA15_ok : checkAfeChunk afeA15 = true := rfl

private lemma zA15 : HasHardyZZeros ((652159 : ℕ) / 1000) ((685627 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA15_ok

private def afeA16 : List (ℕ × ℕ × Bool × ℕ) := [
  (685627, 15, false, 26184), (687152, 15, true, 26213), (688665, 15, false, 26242),
  (689922, 15, true, 26266), (691364, 15, false, 26293), (692778, 15, true, 26320),
  (693855, 15, false, 26341), (695130, 15, true, 26365), (696221, 15, false, 26386),
  (697879, 15, true, 26417), (699656, 15, false, 26451), (700749, 15, true, 26471),
  (701811, 15, false, 26491), (703131, 15, true, 26516), (704580, 15, false, 26543),
  (705708, 15, true, 26565), (707227, 15, false, 26593), (708749, 15, true, 26622),
  (710085, 15, false, 26647), (711477, 18, true, 26673), (712367, 18, false, 26690),
  (713549, 15, true, 26712), (715098, 15, false, 26741), (716729, 15, true, 26771),
  (718050, 15, false, 26796), (719220, 15, true, 26818)
]

private lemma afeA16_ok : checkAfeChunk afeA16 = true := rfl

private lemma zA16 : HasHardyZZeros ((685627 : ℕ) / 1000) ((719220 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA16_ok

private def afeA17 : List (ℕ × ℕ × Bool × ℕ) := [
  (719220, 15, true, 26818), (720524, 15, false, 26842), (721814, 15, true, 26866),
  (723062, 15, false, 26889), (724240, 15, true, 26911), (725809, 15, false, 26940),
  (727596, 15, true, 26973), (728582, 28, false, 26992), (729671, 15, true, 27012),
  (730917, 15, false, 27035), (732188, 15, true, 27058), (733804, 15, false, 27088),
  (735229, 15, true, 27115), (736409, 15, false, 27136), (737817, 15, true, 27162),
  (739179, 15, false, 27187), (740242, 20, true, 27207), (741284, 15, false, 27226),
  (742933, 15, true, 27256), (744547, 15, false, 27286), (745864, 15, true, 27310),
  (747028, 15, false, 27331), (747987, 20, true, 27349), (749450, 15, false, 27376),
  (750811, 25, true, 27400), (752023, 15, false, 27423)
]

private lemma afeA17_ok : checkAfeChunk afeA17 = true := rfl

private lemma zA17 : HasHardyZZeros ((719220 : ℕ) / 1000) ((752023 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA17_ok

private def afeA18 : List (ℕ × ℕ × Bool × ℕ) := [
  (752023, 15, false, 27423), (753605, 15, true, 27451), (755005, 15, false, 27477),
  (756304, 15, true, 27500), (757435, 15, false, 27521), (758501, 18, true, 27540),
  (759730, 15, false, 27563), (761370, 15, true, 27592), (763057, 15, false, 27623),
  (763950, 18, true, 27639), (765286, 15, false, 27663), (766653, 15, true, 27688),
  (767750, 15, false, 27708), (769058, 15, true, 27731), (770451, 15, false, 27756),
  (771922, 15, true, 27783), (773482, 15, false, 27811), (774583, 18, true, 27831),
  (775571, 18, false, 27849), (776715, 15, true, 27869), (778229, 15, false, 27896),
  (779753, 15, true, 27924), (781154, 15, false, 27949), (782368, 22, true, 27970),
  (783528, 15, false, 27991), (784941, 15, true, 28016)
]

private lemma afeA18_ok : checkAfeChunk afeA18 = true := rfl

private lemma zA18 : HasHardyZZeros ((752023 : ℕ) / 1000) ((784941 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA18_ok

private def afeA19 : List (ℕ × ℕ × Bool × ℕ) := [
  (784941, 15, true, 28016), (786100, 18, false, 28037), (787066, 15, true, 28054),
  (788764, 15, false, 28084), (790407, 15, true, 28114), (791549, 15, false, 28134),
  (792658, 25, true, 28154), (793766, 15, false, 28173), (795102, 15, true, 28197),
  (796435, 15, false, 28221), (797913, 15, true, 28247), (799181, 15, false, 28269),
  (800531, 15, true, 28293), (802026, 18, false, 28320), (802893, 20, true, 28335),
  (804079, 15, false, 28356), (805367, 15, true, 28378), (807007, 15, false, 28407),
  (808622, 15, true, 28436), (809639, 18, false, 28454), (810688, 15, true, 28472),
  (811978, 15, false, 28495), (813345, 15, true, 28519), (814500, 15, false, 28539),
  (815892, 15, true, 28563), (817471, 15, false, 28591)
]

private lemma afeA19_ok : checkAfeChunk afeA19 = true := rfl

private lemma zA19 : HasHardyZZeros ((784941 : ℕ) / 1000) ((817471 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA19_ok

private def afeA20 : List (ℕ × ℕ × Bool × ℕ) := [
  (817471, 15, false, 28591), (818792, 15, true, 28614), (819963, 15, false, 28634),
  (821168, 18, true, 28656), (821980, 22, false, 28670), (823595, 15, true, 28698),
  (825207, 15, false, 28726), (826472, 15, true, 28748), (827643, 15, false, 28768),
  (828909, 15, true, 28790), (830167, 15, false, 28812), (831348, 18, true, 28833),
  (832462, 15, false, 28852), (833910, 15, true, 28877), (835468, 15, false, 28904),
  (836987, 20, true, 28930), (837843, 18, false, 28945), (838918, 15, true, 28964),
  (840251, 15, false, 28987), (841539, 15, true, 29009), (842998, 15, false, 29034),
  (844486, 18, true, 29060), (845570, 15, false, 29078), (846994, 15, true, 29103),
  (848231, 25, false, 29124), (849245, 15, true, 29141)
]

private lemma afeA20_ok : checkAfeChunk afeA20 = true := rfl

private lemma zA20 : HasHardyZZeros ((817471 : ℕ) / 1000) ((849245 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA20_ok

private def afeA21 : List (ℕ × ℕ × Bool × ℕ) := [
  (849245, 15, true, 29141), (850293, 15, false, 29159), (851904, 15, true, 29187),
  (853583, 15, false, 29216), (854691, 15, true, 29235), (855885, 15, false, 29255),
  (856939, 18, true, 29273), (858187, 15, false, 29294), (859582, 15, true, 29318),
  (860791, 18, false, 29339), (862180, 15, true, 29362), (863708, 15, false, 29388),
  (864905, 15, true, 29409), (866009, 20, false, 29428), (867122, 15, true, 29446),
  (868231, 15, false, 29465), (869759, 15, true, 29491), (871384, 15, false, 29519),
  (872598, 18, true, 29539), (873544, 18, false, 29555), (874947, 15, true, 29579),
  (876293, 20, false, 29602), (877181, 15, true, 29617), (878604, 15, false, 29641),
  (880108, 15, true, 29666), (881533, 15, false, 29690)
]

private lemma afeA21_ok : checkAfeChunk afeA21 = true := rfl

private lemma zA21 : HasHardyZZeros ((849245 : ℕ) / 1000) ((881533 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA21_ok

private def afeA22 : List (ℕ × ℕ × Bool × ℕ) := [
  (881533, 15, false, 29690), (882856, 18, true, 29712), (883815, 20, false, 29729),
  (884790, 18, true, 29745), (886142, 15, false, 29768), (887664, 15, true, 29793),
  (889042, 15, false, 29816), (890274, 15, true, 29837), (891521, 15, false, 29858),
  (892753, 18, true, 29878), (894003, 15, false, 29899), (895142, 22, true, 29918),
  (896138, 15, false, 29935), (897797, 15, true, 29963), (899508, 18, false, 29991),
  (900354, 18, true, 30005), (901546, 15, false, 30025), (902672, 18, true, 30044),
  (903982, 15, false, 30066), (905267, 15, true, 30087), (906652, 15, false, 30110),
  (907995, 18, true, 30132), (909260, 15, false, 30153), (910658, 15, true, 30177),
  (911728, 18, false, 30194), (912602, 25, true, 30209)
]

private lemma afeA22_ok : checkAfeChunk afeA22 = true := rfl

private lemma zA22 : HasHardyZZeros ((881533 : ℕ) / 1000) ((912602 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA22_ok

private def afeA23 : List (ℕ × ℕ × Bool × ℕ) := [
  (912602, 25, true, 30209), (913968, 15, false, 30231), (915543, 15, true, 30257),
  (917017, 15, false, 30282), (918280, 18, true, 30303), (919142, 22, false, 30317),
  (920388, 15, true, 30337), (921762, 15, false, 30360), (922893, 18, true, 30379),
  (924104, 15, false, 30399), (925662, 15, true, 30424), (927136, 15, false, 30448),
  (928257, 18, true, 30467), (929269, 18, false, 30483), (930442, 15, true, 30503),
  (931473, 18, false, 30520), (933119, 15, true, 30546), (934660, 18, false, 30572),
  (935673, 15, true, 30588), (936881, 15, false, 30608), (938204, 15, true, 30630),
  (939343, 22, false, 30648), (940484, 15, true, 30667), (941649, 15, false, 30686),
  (943120, 15, true, 30710), (944703, 15, false, 30736)
]

private lemma afeA23_ok : checkAfeChunk afeA23 = true := rfl

private lemma zA23 : HasHardyZZeros ((912602 : ℕ) / 1000) ((944703 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA23_ok

private def afeA24 : List (ℕ × ℕ × Bool × ℕ) := [
  (944703, 15, false, 30736), (945906, 15, true, 30755), (946922, 35, false, 30772),
  (947840, 15, true, 30787), (949249, 15, false, 30809), (950593, 15, true, 30831),
  (951881, 15, false, 30852), (953359, 15, true, 30876), (954479, 18, false, 30894),
  (955752, 15, true, 30915), (957051, 18, false, 30936), (958008, 18, true, 30951),
  (959041, 15, false, 30968), (960564, 15, true, 30992), (962275, 15, false, 31020),
  (963374, 25, true, 31038), (964385, 15, false, 31054), (965583, 15, true, 31073),
  (966804, 15, false, 31093), (968004, 15, true, 31112), (969381, 15, false, 31134),
  (970598, 15, true, 31154), (972023, 15, false, 31177), (973495, 20, true, 31200),
  (974369, 18, false, 31214), (975477, 15, true, 31232)
]

private lemma afeA24_ok : checkAfeChunk afeA24 = true := rfl

private lemma zA24 : HasHardyZZeros ((944703 : ℕ) / 1000) ((975477 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA24_ok

private def afeA25 : List (ℕ × ℕ × Bool × ℕ) := [
  (975477, 15, true, 31232), (976585, 18, false, 31250), (977934, 15, true, 31271),
  (979582, 15, false, 31298), (980898, 18, true, 31319), (981842, 18, false, 31334),
  (983045, 15, true, 31353), (984381, 15, false, 31374), (985612, 18, true, 31394),
  (986475, 18, false, 31408), (987986, 15, true, 31432), (989547, 15, false, 31457),
  (990741, 15, true, 31476), (991983, 15, false, 31495), (992972, 28, true, 31511),
  (993929, 18, false, 31526), (995395, 15, true, 31549), (996859, 15, false, 31573),
  (998104, 15, true, 31592), (999309, 15, false, 31611), (1000570, 15, true, 31631),
  (1001824, 18, false, 31651), (1002836, 20, true, 31667), (1004042, 15, false, 31686),
  (1005153, 15, true, 31704), (1006775, 15, false, 31729)
]

private lemma afeA25_ok : checkAfeChunk afeA25 = true := rfl

private lemma zA25 : HasHardyZZeros ((975477 : ℕ) / 1000) ((1006775 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA25_ok

private def afeA26 : List (ℕ × ℕ × Bool × ℕ) := [
  (1006775, 15, false, 31729), (1008362, 18, true, 31754), (1009301, 18, false, 31769),
  (1010226, 22, true, 31784), (1011490, 15, false, 31803), (1012734, 20, true, 31823),
  (1013956, 15, false, 31842), (1015375, 15, true, 31864), (1016663, 15, false, 31885),
  (1017936, 15, true, 31905), (1019193, 15, false, 31924), (1020365, 20, true, 31943),
  (1021263, 22, false, 31957), (1022349, 15, true, 31974), (1023957, 15, false, 31999),
  (1025487, 22, true, 32023), (1026588, 15, false, 32040), (1027798, 22, true, 32059),
  (1028733, 18, false, 32073), (1030062, 15, true, 32094), (1031365, 18, false, 32114),
  (1032372, 15, true, 32130), (1033803, 15, false, 32152), (1035325, 15, true, 32176),
  (1036569, 20, false, 32195), (1037556, 18, true, 32211)
]

private lemma afeA26_ok : checkAfeChunk afeA26 = true := rfl

private lemma zA26 : HasHardyZZeros ((1006775 : ℕ) / 1000) ((1037556 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA26_ok

private def afeA27 : List (ℕ × ℕ × Bool × ℕ) := [
  (1037556, 18, true, 32211), (1038583, 18, false, 32227), (1039730, 15, true, 32244),
  (1041011, 15, false, 32264), (1042523, 15, true, 32288), (1043980, 18, false, 32310),
  (1044840, 22, true, 32323), (1046098, 15, false, 32343), (1047494, 18, true, 32365),
  (1048471, 18, false, 32380), (1049527, 18, true, 32396), (1050865, 15, false, 32417),
  (1052328, 15, true, 32439), (1053860, 15, false, 32463), (1054891, 40, true, 32479),
  (1055930, 18, false, 32495), (1056895, 28, true, 32509), (1058219, 15, false, 32530),
  (1059637, 15, true, 32552), (1060820, 15, false, 32570), (1062208, 15, true, 32591),
  (1063435, 15, false, 32610), (1064597, 18, true, 32628), (1065793, 15, false, 32646),
  (1066893, 20, true, 32663), (1067733, 22, false, 32676)
]

private lemma afeA27_ok : checkAfeChunk afeA27 = true := rfl

private lemma zA27 : HasHardyZZeros ((1037556 : ℕ) / 1000) ((1067733 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA27_ok

private def afeA28 : List (ℕ × ℕ × Bool × ℕ) := [
  (1067733, 22, false, 32676), (1069390, 15, true, 32701), (1070969, 15, false, 32725),
  (1072035, 18, true, 32741), (1073057, 18, false, 32757), (1074218, 15, true, 32775),
  (1075507, 15, false, 32794), (1076596, 18, true, 32811), (1077872, 15, false, 32830),
  (1079229, 15, true, 32851), (1080490, 15, false, 32870), (1081883, 15, true, 32891),
  (1083107, 35, false, 32910), (1083829, 22, true, 32921), (1084989, 15, false, 32939),
  (1086343, 15, true, 32959), (1087834, 15, false, 32982), (1089224, 15, true, 33003),
  (1090329, 18, false, 33020), (1091296, 18, true, 33034), (1092585, 15, false, 33054),
  (1093863, 18, true, 33073), (1094916, 18, false, 33089), (1095966, 15, true, 33105),
  (1097499, 15, false, 33128), (1099075, 22, true, 33152)
]

private lemma afeA28_ok : checkAfeChunk afeA28 = true := rfl

private lemma zA28 : HasHardyZZeros ((1067733 : ℕ) / 1000) ((1099075 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA28_ok

private def afeA29 : List (ℕ × ℕ × Bool × ℕ) := [
  (1099075, 22, true, 33152), (1099967, 18, false, 33165), (1101144, 18, true, 33183),
  (1102196, 22, false, 33199), (1103260, 15, true, 33215), (1104675, 15, false, 33236),
  (1106138, 15, true, 33258), (1107274, 15, false, 33275), (1108467, 15, true, 33293),
  (1109737, 15, false, 33312), (1110944, 18, true, 33330), (1111939, 20, false, 33345),
  (1112964, 18, true, 33361), (1114315, 15, false, 33381), (1115840, 15, true, 33404),
  (1117258, 15, false, 33425), (1118289, 25, true, 33440), (1119118, 20, false, 33453),
  (1120399, 15, true, 33472), (1121742, 15, false, 33492), (1122780, 20, true, 33507),
  (1124208, 15, false, 33529), (1125539, 22, true, 33549), (1126711, 15, false, 33566),
  (1128005, 20, true, 33585), (1129080, 18, false, 33601)
]

private lemma afeA29_ok : checkAfeChunk afeA29 = true := rfl

private lemma zA29 : HasHardyZZeros ((1099075 : ℕ) / 1000) ((1129080 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA29_ok

private def afeA30 : List (ℕ × ℕ × Bool × ℕ) := [
  (1129080, 18, false, 33601), (1130061, 25, true, 33616), (1131054, 15, false, 33631),
  (1132602, 15, true, 33654), (1134179, 15, false, 33677), (1135224, 20, true, 33693),
  (1136314, 15, false, 33709), (1137541, 18, true, 33727), (1138572, 18, false, 33742),
  (1139857, 15, true, 33761), (1140992, 22, false, 33778), (1142140, 15, true, 33795),
  (1143724, 15, false, 33818), (1145098, 20, true, 33839), (1146031, 20, false, 33853),
  (1147040, 20, true, 33867), (1148115, 18, false, 33883), (1149367, 15, true, 33902),
  (1150773, 15, false, 33923), (1152184, 15, true, 33943), (1153369, 18, false, 33961),
  (1154334, 20, true, 33975), (1155659, 15, false, 33994), (1156986, 22, true, 34014),
  (1157746, 25, false, 34025), (1158889, 15, true, 34042)
]

private lemma afeA30_ok : checkAfeChunk afeA30 = true := rfl

private lemma zA30 : HasHardyZZeros ((1129080 : ℕ) / 1000) ((1158889 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeA30_ok

/-- 779 distinct zeros of `hardyZ` in the open interval `(27 / 2, 1158889 / 1000)`. -/
theorem tableA_hardyZ_zeros :
    ∃ zs : Finset ℝ, zs.card = 779 ∧
      ∀ t ∈ zs, (27 / 2 : ℝ) < t ∧ t < (1158889 / 1000 : ℝ) ∧ hardyZ t = 0 := by
  have h : HasHardyZZeros ((13500 : ℕ) / 1000) ((1158889 : ℕ) / 1000) 779 :=
    merge_zero_sets
      (merge_zero_sets
        (merge_zero_sets
          (merge_zero_sets (merge_zero_sets zEm zBridge) (merge_zero_sets zA01 zA02))
          (merge_zero_sets (merge_zero_sets zA03 zA04) (merge_zero_sets zA05 zA06)))
        (merge_zero_sets
          (merge_zero_sets (merge_zero_sets zA07 zA08) (merge_zero_sets zA09 zA10))
          (merge_zero_sets (merge_zero_sets zA11 zA12) (merge_zero_sets zA13 zA14))))
      (merge_zero_sets
        (merge_zero_sets
          (merge_zero_sets (merge_zero_sets zA15 zA16) (merge_zero_sets zA17 zA18))
          (merge_zero_sets (merge_zero_sets zA19 zA20) (merge_zero_sets zA21 zA22)))
        (merge_zero_sets
          (merge_zero_sets (merge_zero_sets zA23 zA24) (merge_zero_sets zA25 zA26))
          (merge_zero_sets (merge_zero_sets zA27 zA28) (merge_zero_sets zA29 zA30))))
  obtain ⟨_, zs, hcard, hmem⟩ := h
  refine ⟨zs, hcard, fun t ht ↦ ?_⟩
  have := hmem t ht
  norm_num at this ⊢
  exact this

end Nat.ExplicitPrimeAbundancy
