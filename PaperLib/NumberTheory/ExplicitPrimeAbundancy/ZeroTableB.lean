module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedAfeVerify

/-!
# Verified Sign-Change Table B for Hardy's $Z$-Function ($1158.889 < t < 2002.5$)

This module certifies 740 distinct zeros of Hardy's $Z$-function in the open interval
$(1158889/1000, 4005/2)$ by kernel-checked sign evaluations (`FixedAfeVerify`) and the
intermediate value theorem on `continuous_hardyZ`.

## Main Results
- `Nat.ExplicitPrimeAbundancy.tableB_hardyZ_zeros`:
  existence of 740 distinct zeros of `hardyZ` in `(1158889 / 1000, 4005 / 2)`.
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

/-! ### Rational-AFE Sign-Change Chunks (Table B) -/

private def afeB01 : List (ℕ × ℕ × Bool × ℕ) := [
  (1158889, 15, true, 34042), (1160439, 15, false, 34065), (1161888, 15, true, 34086),
  (1163033, 18, false, 34103), (1164167, 20, true, 34119), (1165032, 28, false, 34132),
  (1166191, 15, true, 34149), (1167515, 15, false, 34168), (1168892, 15, true, 34189),
  (1170081, 18, false, 34206), (1171292, 15, true, 34224), (1172654, 15, false, 34244),
  (1173769, 18, true, 34260), (1174724, 20, false, 34274), (1175925, 18, true, 34291),
  (1176893, 22, false, 34305), (1178404, 15, true, 34327), (1180082, 18, false, 34352),
  (1180960, 25, true, 34365), (1181991, 18, false, 34380), (1183148, 18, true, 34396),
  (1184434, 15, false, 34415), (1185515, 18, true, 34431), (1186684, 15, false, 34448),
  (1188101, 15, true, 34468), (1189410, 15, false, 34487)
]

private lemma afeB01_ok : checkAfeChunk afeB01 = true := rfl

private lemma zB01 : HasHardyZZeros ((1158889 : ℕ) / 1000) ((1189410 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB01_ok

private def afeB02 : List (ℕ × ℕ × Bool × ℕ) := [
  (1189410, 15, false, 34487), (1190647, 15, true, 34505), (1191813, 22, false, 34522),
  (1192772, 20, true, 34536), (1193618, 25, false, 34548), (1195055, 15, true, 34569),
  (1196553, 15, false, 34591), (1197798, 15, true, 34609), (1199022, 22, false, 34626),
  (1200004, 18, true, 34641), (1201172, 18, false, 34657), (1202407, 15, true, 34675),
  (1203496, 22, false, 34691), (1204534, 15, true, 34706), (1205928, 15, false, 34726),
  (1207511, 15, true, 34749), (1208704, 28, false, 34766), (1209489, 22, true, 34777),
  (1210658, 15, false, 34794), (1211765, 22, true, 34810), (1212930, 15, false, 34827),
  (1214404, 15, true, 34848), (1215747, 18, false, 34867), (1216729, 18, true, 34881),
  (1218019, 15, false, 34900), (1219304, 22, true, 34918)
]

private lemma afeB02_ok : checkAfeChunk afeB02 = true := rfl

private lemma zB02 : HasHardyZZeros ((1189410 : ℕ) / 1000) ((1219304 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB02_ok

private def afeB03 : List (ℕ × ℕ × Bool × ℕ) := [
  (1219304, 22, true, 34918), (1220275, 20, false, 34932), (1221299, 18, true, 34947),
  (1222386, 15, false, 34962), (1223985, 15, true, 34985), (1225395, 18, false, 35005),
  (1226474, 18, true, 35021), (1227575, 25, false, 35036), (1228399, 20, true, 35048),
  (1229778, 15, false, 35068), (1231073, 18, true, 35086), (1232094, 18, false, 35101),
  (1233404, 15, true, 35119), (1234829, 15, false, 35140), (1235950, 20, true, 35156),
  (1237108, 18, false, 35172), (1238217, 30, true, 35188), (1239078, 20, false, 35200),
  (1240284, 15, true, 35217), (1241832, 15, false, 35239), (1243285, 25, true, 35260),
  (1244195, 18, false, 35273), (1245254, 20, true, 35288), (1246514, 15, false, 35306),
  (1247718, 22, true, 35323), (1248666, 18, false, 35336)
]

private lemma afeB03_ok : checkAfeChunk afeB03 = true := rfl

private lemma zB03 : HasHardyZZeros ((1219304 : ℕ) / 1000) ((1248666 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB03_ok

private def afeB04 : List (ℕ × ℕ × Bool × ℕ) := [
  (1248666, 18, false, 35336), (1249916, 15, true, 35354), (1251166, 15, false, 35371),
  (1252566, 15, true, 35391), (1254014, 20, false, 35412), (1254919, 22, true, 35424),
  (1255834, 25, false, 35437), (1256930, 15, true, 35453), (1258222, 15, false, 35471),
  (1259562, 15, true, 35490), (1260915, 15, false, 35509), (1262084, 18, true, 35525),
  (1263117, 18, false, 35540), (1264317, 18, true, 35557), (1265507, 18, false, 35573),
  (1266639, 20, true, 35589), (1267404, 30, false, 35600), (1268972, 15, true, 35622),
  (1270576, 15, false, 35645), (1271609, 20, true, 35659), (1272672, 18, false, 35674),
  (1273729, 20, true, 35689), (1274689, 20, false, 35702), (1276054, 15, true, 35721),
  (1277302, 18, false, 35739), (1278548, 15, true, 35756)
]

private lemma afeB04_ok : checkAfeChunk afeB04 = true := rfl

private lemma zB04 : HasHardyZZeros ((1248666 : ℕ) / 1000) ((1278548 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB04_ok

private def afeB05 : List (ℕ × ℕ × Bool × ℕ) := [
  (1278548, 15, true, 35756), (1279745, 18, false, 35773), (1280992, 15, true, 35790),
  (1282297, 18, false, 35809), (1283167, 40, true, 35821), (1284172, 18, false, 35835),
  (1285317, 18, true, 35851), (1286638, 15, false, 35869), (1288112, 15, true, 35890),
  (1289540, 20, false, 35910), (1290261, 40, true, 35920), (1291335, 18, false, 35935),
  (1292642, 15, true, 35953), (1293806, 22, false, 35969), (1294804, 15, true, 35983),
  (1296155, 15, false, 36002), (1297456, 15, true, 36020), (1298773, 18, false, 36038),
  (1299893, 18, true, 36054), (1300993, 20, false, 36069), (1301922, 22, true, 36082),
  (1302903, 18, false, 36095), (1304337, 15, true, 36115), (1305899, 15, false, 36137),
  (1306888, 20, true, 36150), (1308042, 15, false, 36166)
]

private lemma afeB05_ok : checkAfeChunk afeB05 = true := rfl

private lemma zB05 : HasHardyZZeros ((1278548 : ℕ) / 1000) ((1308042 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB05_ok

private def afeB06 : List (ℕ × ℕ × Bool × ℕ) := [
  (1308042, 15, false, 36166), (1309205, 28, true, 36182), (1310321, 18, false, 36198),
  (1311512, 18, true, 36214), (1312553, 18, false, 36229), (1313593, 15, true, 36243),
  (1315133, 15, false, 36264), (1316599, 18, true, 36284), (1317567, 20, false, 36298),
  (1318560, 25, true, 36311), (1319489, 18, false, 36324), (1320780, 15, true, 36342),
  (1321943, 18, false, 36358), (1323241, 15, true, 36376), (1324681, 18, false, 36396),
  (1325610, 20, true, 36408), (1326809, 15, false, 36425), (1328197, 18, true, 36444),
  (1329124, 60, false, 36457), (1329942, 18, true, 36468), (1331199, 15, false, 36485),
  (1332751, 15, true, 36506), (1334156, 18, false, 36526), (1335173, 20, true, 36540),
  (1336193, 20, false, 36553), (1337240, 20, true, 36568)
]

private lemma afeB06_ok : checkAfeChunk afeB06 = true := rfl

private lemma zB06 : HasHardyZZeros ((1308042 : ℕ) / 1000) ((1337240 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB06_ok

private def afeB07 : List (ℕ × ℕ × Bool × ℕ) := [
  (1337240, 20, true, 36568), (1338368, 15, false, 36583), (1339675, 15, true, 36601),
  (1340796, 20, false, 36616), (1341960, 15, true, 36632), (1343305, 15, false, 36651),
  (1344684, 18, true, 36669), (1345604, 40, false, 36682), (1346715, 18, true, 36697),
  (1347769, 28, false, 36711), (1348658, 18, true, 36724), (1350191, 15, false, 36744),
  (1351707, 18, true, 36765), (1352783, 18, false, 36780), (1353685, 35, true, 36792),
  (1354874, 15, false, 36808), (1356143, 20, true, 36825), (1357188, 18, false, 36840),
  (1358150, 22, true, 36853), (1359524, 15, false, 36871), (1360893, 15, true, 36890),
  (1362126, 15, false, 36906), (1363407, 22, true, 36924), (1364228, 25, false, 36935),
  (1365082, 20, true, 36947), (1366379, 15, false, 36964)
]

private lemma afeB07_ok : checkAfeChunk afeB07 = true := rfl

private lemma zB07 : HasHardyZZeros ((1337240 : ℕ) / 1000) ((1366379 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB07_ok

private def afeB08 : List (ℕ × ℕ × Bool × ℕ) := [
  (1366379, 15, false, 36964), (1367717, 15, true, 36982), (1369008, 15, false, 37000),
  (1370266, 18, true, 37017), (1371330, 20, false, 37031), (1372445, 18, true, 37046),
  (1373679, 18, false, 37063), (1374728, 18, true, 37077), (1375732, 20, false, 37090),
  (1376771, 18, true, 37104), (1378305, 15, false, 37125), (1379892, 28, true, 37146),
  (1380657, 22, false, 37157), (1381710, 18, true, 37171), (1382822, 20, false, 37186),
  (1383928, 18, true, 37201), (1385115, 15, false, 37217), (1386412, 15, true, 37234),
  (1387624, 22, false, 37250), (1388744, 15, true, 37265), (1390079, 18, false, 37283),
  (1391222, 20, true, 37299), (1392248, 25, false, 37312), (1393079, 22, true, 37323),
  (1394304, 15, false, 37340), (1395714, 15, true, 37359)
]

private lemma afeB08_ok : checkAfeChunk afeB08 = true := rfl

private lemma zB08 : HasHardyZZeros ((1366379 : ℕ) / 1000) ((1395714 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB08_ok

private def afeB09 : List (ℕ × ℕ × Bool × ℕ) := [
  (1395714, 15, true, 37359), (1397125, 15, false, 37378), (1398286, 20, true, 37393),
  (1399289, 22, false, 37407), (1400163, 25, true, 37418), (1401495, 15, false, 37436),
  (1402769, 30, true, 37453), (1403593, 20, false, 37464), (1404920, 15, true, 37482),
  (1406305, 15, false, 37500), (1407558, 18, true, 37517), (1408669, 18, false, 37532),
  (1409673, 25, true, 37545), (1410642, 20, false, 37558), (1411647, 22, true, 37571),
  (1412998, 15, false, 37589), (1414540, 15, true, 37610), (1415684, 45, false, 37625),
  (1416575, 18, true, 37637), (1417820, 15, false, 37653), (1419023, 25, true, 37669),
  (1419969, 20, false, 37682), (1421134, 18, true, 37697), (1422187, 22, false, 37711),
  (1423562, 15, true, 37730), (1425027, 15, false, 37749)
]

private lemma afeB09_ok : checkAfeChunk afeB09 = true := rfl

private lemma zB09 : HasHardyZZeros ((1395714 : ℕ) / 1000) ((1425027 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB09_ok

private def afeB10 : List (ℕ × ℕ × Bool × ℕ) := [
  (1425027, 15, false, 37749), (1426220, 22, true, 37765), (1427006, 28, false, 37775),
  (1428041, 18, true, 37789), (1429174, 18, false, 37804), (1430434, 15, true, 37821),
  (1431634, 18, false, 37836), (1432936, 15, true, 37854), (1434166, 20, false, 37870),
  (1435194, 18, true, 37883), (1436383, 18, false, 37899), (1437577, 25, true, 37915),
  (1438478, 25, false, 37927), (1439320, 22, true, 37938), (1440909, 15, false, 37959),
  (1442388, 18, true, 37978), (1443420, 18, false, 37992), (1444505, 22, true, 38006),
  (1445451, 22, false, 38019), (1446598, 18, true, 38034), (1447775, 18, false, 38049),
  (1448906, 18, true, 38064), (1450131, 15, false, 38080), (1451305, 18, true, 38095),
  (1452692, 15, false, 38114), (1453957, 30, true, 38130)
]

private lemma afeB10_ok : checkAfeChunk afeB10 = true := rfl

private lemma zB10 : HasHardyZZeros ((1425027 : ℕ) / 1000) ((1453957 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB10_ok

private def afeB11 : List (ℕ × ℕ × Bool × ℕ) := [
  (1453957, 30, true, 38130), (1454768, 22, false, 38141), (1455783, 22, true, 38154),
  (1456922, 18, false, 38169), (1458009, 18, true, 38183), (1459426, 15, false, 38202),
  (1460939, 25, true, 38222), (1461756, 20, false, 38232), (1462828, 20, true, 38246),
  (1463992, 18, false, 38262), (1465233, 18, true, 38278), (1466198, 25, false, 38290),
  (1467225, 18, true, 38304), (1468608, 15, false, 38322), (1469995, 15, true, 38340),
  (1471178, 28, false, 38355), (1472224, 18, true, 38369), (1473335, 28, false, 38384),
  (1473998, 35, true, 38392), (1475337, 15, false, 38410), (1476696, 15, true, 38427),
  (1477938, 18, false, 38443), (1479101, 18, true, 38459), (1480264, 18, false, 38474),
  (1481366, 18, true, 38488), (1482498, 20, false, 38503)
]

private lemma afeB11_ok : checkAfeChunk afeB11 = true := rfl

private lemma zB11 : HasHardyZZeros ((1453957 : ℕ) / 1000) ((1482498 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB11_ok

private def afeB12 : List (ℕ × ℕ × Bool × ℕ) := [
  (1482498, 20, false, 38503), (1483588, 20, true, 38517), (1484515, 25, false, 38529),
  (1485630, 15, true, 38543), (1487144, 15, false, 38563), (1488570, 18, true, 38581),
  (1489576, 28, false, 38595), (1490356, 28, true, 38605), (1491501, 18, false, 38619),
  (1492755, 18, true, 38636), (1493784, 20, false, 38649), (1495043, 15, true, 38665),
  (1496352, 15, false, 38682), (1497406, 20, true, 38696), (1498600, 15, false, 38711),
  (1499961, 25, true, 38729), (1500735, 28, false, 38739), (1501794, 20, true, 38752),
  (1502756, 20, false, 38765), (1504176, 15, true, 38783), (1505662, 18, false, 38802),
  (1506717, 18, true, 38816), (1507831, 22, false, 38830), (1508767, 22, true, 38842),
  (1509891, 18, false, 38857), (1511157, 15, true, 38873)
]

private lemma afeB12_ok : checkAfeChunk afeB12 = true := rfl

private lemma zB12 : HasHardyZZeros ((1482498 : ℕ) / 1000) ((1511157 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB12_ok

private def afeB13 : List (ℕ × ℕ × Bool × ℕ) := [
  (1511157, 15, true, 38873), (1512257, 25, false, 38887), (1513140, 18, true, 38899),
  (1514649, 15, false, 38918), (1516036, 20, true, 38936), (1517014, 20, false, 38948),
  (1518067, 28, true, 38962), (1519078, 20, false, 38975), (1520034, 28, true, 38987),
  (1521251, 15, false, 39003), (1522615, 15, true, 39020), (1523981, 18, false, 39038),
  (1524976, 28, true, 39050), (1525957, 18, false, 39063), (1527222, 18, true, 39079),
  (1528437, 22, false, 39095), (1529202, 40, true, 39105), (1530362, 15, false, 39119),
  (1531622, 15, true, 39135), (1532971, 15, false, 39153), (1534349, 18, true, 39170),
  (1535370, 28, false, 39183), (1536238, 25, true, 39194), (1537187, 20, false, 39206),
  (1538477, 15, true, 39223), (1539667, 20, false, 39238)
]

private lemma afeB13_ok : checkAfeChunk afeB13 = true := rfl

private lemma zB13 : HasHardyZZeros ((1511157 : ℕ) / 1000) ((1539667 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB13_ok

private def afeB14 : List (ℕ × ℕ × Bool × ℕ) := [
  (1539667, 20, false, 39238), (1540886, 15, true, 39254), (1542119, 20, false, 39269),
  (1543308, 18, true, 39284), (1544477, 25, false, 39299), (1545463, 18, true, 39312),
  (1546633, 20, false, 39327), (1547552, 28, true, 39338), (1548446, 18, false, 39350),
  (1550073, 15, true, 39370), (1551567, 22, false, 39389), (1552371, 25, true, 39400),
  (1553447, 18, false, 39413), (1554539, 22, true, 39427), (1555604, 18, false, 39441),
  (1556778, 18, true, 39456), (1557867, 20, false, 39469), (1559060, 15, true, 39484),
  (1560329, 18, false, 39500), (1561566, 15, true, 39516), (1562849, 22, false, 39532),
  (1563782, 28, true, 39544), (1564583, 28, false, 39554), (1565726, 18, true, 39569),
  (1567013, 15, false, 39585), (1568323, 15, true, 39602)
]

private lemma afeB14_ok : checkAfeChunk afeB14 = true := rfl

private lemma zB14 : HasHardyZZeros ((1539667 : ℕ) / 1000) ((1568323 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB14_ok

private def afeB15 : List (ℕ × ℕ × Bool × ℕ) := [
  (1568323, 15, true, 39602), (1569616, 15, false, 39618), (1570750, 30, true, 39632),
  (1571486, 25, false, 39641), (1572826, 15, true, 39658), (1574018, 35, false, 39673),
  (1574934, 20, true, 39685), (1575926, 28, false, 39697), (1577238, 15, true, 39714),
  (1578746, 15, false, 39733), (1579900, 22, true, 39747), (1580868, 22, false, 39760),
  (1581847, 22, true, 39772), (1582862, 22, false, 39785), (1583857, 20, true, 39797),
  (1585265, 15, false, 39815), (1586613, 20, true, 39832), (1587583, 20, false, 39844),
  (1588761, 18, true, 39859), (1590024, 18, false, 39875), (1591065, 30, true, 39888),
  (1592031, 20, false, 39900), (1593111, 22, true, 39913), (1594057, 20, false, 39925),
  (1595464, 15, true, 39943), (1596976, 18, false, 39962)
]

private lemma afeB15_ok : checkAfeChunk afeB15 = true := rfl

private lemma zB15 : HasHardyZZeros ((1568323 : ℕ) / 1000) ((1596976 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB15_ok

private def afeB16 : List (ℕ × ℕ × Bool × ℕ) := [
  (1596976, 18, false, 39962), (1598033, 25, true, 39975), (1598961, 25, false, 39987),
  (1599854, 30, true, 39998), (1601072, 15, false, 40013), (1602318, 20, true, 40028),
  (1603278, 22, false, 40040), (1604588, 15, true, 40057), (1605907, 20, false, 40073),
  (1606925, 18, true, 40086), (1608133, 18, false, 40101), (1609302, 22, true, 40116),
  (1610128, 50, false, 40126), (1611024, 20, true, 40137), (1612341, 15, false, 40153),
  (1613813, 15, true, 40172), (1615099, 20, false, 40188), (1615987, 25, true, 40199),
  (1617068, 18, false, 40212), (1618136, 22, true, 40226), (1619244, 18, false, 40239),
  (1620364, 22, true, 40253), (1621437, 18, false, 40267), (1622582, 18, true, 40281),
  (1623897, 15, false, 40297), (1625408, 22, true, 40316)
]

private lemma afeB16_ok : checkAfeChunk afeB16 = true := rfl

private lemma zB16 : HasHardyZZeros ((1596976 : ℕ) / 1000) ((1625408 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB16_ok

private def afeB17 : List (ℕ × ℕ × Bool × ℕ) := [
  (1625408, 22, true, 40316), (1626194, 35, false, 40326), (1627145, 20, true, 40337),
  (1628235, 22, false, 40351), (1629235, 20, true, 40363), (1630504, 15, false, 40379),
  (1631916, 15, true, 40396), (1633119, 25, false, 40411), (1634015, 20, true, 40422),
  (1635118, 18, false, 40436), (1636335, 18, true, 40451), (1637496, 25, false, 40465),
  (1638328, 28, true, 40476), (1639333, 18, false, 40488), (1640861, 15, true, 40507),
  (1642165, 22, false, 40523), (1643237, 18, true, 40536), (1644405, 35, false, 40551),
  (1645187, 25, true, 40560), (1646152, 20, false, 40572), (1647448, 15, true, 40588),
  (1648695, 20, false, 40604), (1649768, 18, true, 40617), (1651075, 18, false, 40633),
  (1652202, 18, true, 40647), (1653362, 18, false, 40661)
]

private lemma afeB17_ok : checkAfeChunk afeB17 = true := rfl

private lemma zB17 : HasHardyZZeros ((1625408 : ℕ) / 1000) ((1653362 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB17_ok

private def afeB18 : List (ℕ × ℕ × Bool × ℕ) := [
  (1653362, 18, false, 40661), (1654466, 28, true, 40675), (1655329, 22, false, 40685),
  (1656469, 20, true, 40699), (1657364, 28, false, 40710), (1658793, 15, true, 40728),
  (1660372, 20, false, 40747), (1661322, 25, true, 40759), (1662135, 35, false, 40769),
  (1663302, 18, true, 40783), (1664512, 22, false, 40798), (1665468, 20, true, 40810),
  (1666628, 18, false, 40824), (1667805, 18, true, 40838), (1669019, 15, false, 40853),
  (1670289, 18, true, 40869), (1671469, 22, false, 40883), (1672425, 25, true, 40895),
  (1673325, 28, false, 40906), (1674264, 22, true, 40917), (1675592, 15, false, 40933),
  (1676960, 15, true, 40950), (1678160, 20, false, 40965), (1679281, 18, true, 40979),
  (1680292, 35, false, 40991), (1681224, 20, true, 41002)
]

private lemma afeB18_ok : checkAfeChunk afeB18 = true := rfl

private lemma zB18 : HasHardyZZeros ((1653362 : ℕ) / 1000) ((1681224 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB18_ok

private def afeB19 : List (ℕ × ℕ × Bool × ℕ) := [
  (1681224, 20, true, 41002), (1682469, 18, false, 41017), (1683677, 25, true, 41032),
  (1684385, 35, false, 41041), (1685676, 15, true, 41056), (1687167, 15, false, 41075),
  (1688464, 22, true, 41090), (1689319, 28, false, 41101), (1690378, 20, true, 41114),
  (1691283, 35, false, 41125), (1692361, 18, true, 41138), (1693536, 18, false, 41152),
  (1694925, 15, true, 41169), (1696202, 22, false, 41184), (1697033, 25, true, 41195),
  (1698287, 15, false, 41210), (1699561, 25, true, 41225), (1700413, 25, false, 41236),
  (1701343, 22, true, 41247), (1702430, 20, false, 41260), (1703676, 15, true, 41275),
  (1705077, 15, false, 41292), (1706417, 35, true, 41308), (1707265, 22, false, 41319),
  (1708213, 28, true, 41330), (1709209, 20, false, 41342)
]

private lemma afeB19_ok : checkAfeChunk afeB19 = true := rfl

private lemma zB19 : HasHardyZZeros ((1681224 : ℕ) / 1000) ((1709209 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB19_ok

private def afeB20 : List (ℕ × ℕ × Bool × ℕ) := [
  (1709209, 20, false, 41342), (1710459, 18, true, 41357), (1711647, 20, false, 41372),
  (1712650, 20, true, 41384), (1713886, 15, false, 41399), (1715216, 18, true, 41415),
  (1716298, 22, false, 41428), (1717372, 20, true, 41441), (1718415, 25, false, 41453),
  (1719339, 28, true, 41464), (1720189, 22, false, 41475), (1721672, 15, true, 41493),
  (1723154, 22, false, 41510), (1724133, 20, true, 41522), (1725187, 25, false, 41535),
  (1726171, 20, true, 41547), (1727308, 18, false, 41560), (1728405, 30, true, 41574),
  (1729404, 18, false, 41586), (1730519, 18, true, 41599), (1731722, 15, false, 41613),
  (1733065, 15, true, 41630), (1734375, 18, false, 41645), (1735378, 40, true, 41657),
  (1735999, 30, false, 41665), (1737179, 18, true, 41679)
]

private lemma afeB20_ok : checkAfeChunk afeB20 = true := rfl

private lemma zB20 : HasHardyZZeros ((1709209 : ℕ) / 1000) ((1737179 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB20_ok

private def afeB21 : List (ℕ × ℕ × Bool × ℕ) := [
  (1737179, 18, true, 41679), (1738339, 20, false, 41693), (1739546, 15, true, 41707),
  (1740893, 15, false, 41724), (1742089, 25, true, 41738), (1742995, 22, false, 41749),
  (1744075, 18, true, 41762), (1745340, 20, false, 41777), (1746346, 35, true, 41789),
  (1747249, 22, false, 41800), (1748212, 22, true, 41811), (1749693, 15, false, 41829),
  (1751180, 22, true, 41847), (1752064, 22, false, 41857), (1753087, 20, true, 41869),
  (1754157, 22, false, 41882), (1754987, 35, true, 41892), (1756202, 15, false, 41907),
  (1757515, 20, true, 41922), (1758612, 18, false, 41935), (1759727, 20, true, 41949),
  (1760953, 18, false, 41963), (1762144, 28, true, 41977), (1763108, 22, false, 41989),
  (1764155, 25, true, 42001), (1765037, 25, false, 42012)
]

private lemma afeB21_ok : checkAfeChunk afeB21 = true := rfl

private lemma zB21 : HasHardyZZeros ((1737179 : ℕ) / 1000) ((1765037 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB21_ok

private def afeB22 : List (ℕ × ℕ × Bool × ℕ) := [
  (1765037, 25, false, 42012), (1766166, 18, true, 42025), (1767486, 15, false, 42041),
  (1768885, 15, true, 42058), (1770086, 45, false, 42072), (1770778, 28, true, 42080),
  (1771827, 20, false, 42093), (1773111, 18, true, 42108), (1774239, 25, false, 42121),
  (1775036, 25, true, 42131), (1776395, 15, false, 42147), (1777649, 20, true, 42162),
  (1778797, 18, false, 42175), (1780053, 20, true, 42190), (1781011, 28, false, 42202),
  (1781897, 25, true, 42212), (1782794, 25, false, 42223), (1783999, 15, true, 42237),
  (1785389, 15, false, 42253), (1786660, 22, true, 42268), (1787632, 20, false, 42280),
  (1788729, 20, true, 42293), (1789846, 20, false, 42306), (1790851, 22, true, 42318),
  (1791935, 18, false, 42331), (1793071, 25, true, 42344)
]

private lemma afeB22_ok : checkAfeChunk afeB22 = true := rfl

private lemma zB22 : HasHardyZZeros ((1765037 : ℕ) / 1000) ((1793071 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB22_ok

private def afeB23 : List (ℕ × ℕ × Bool × ℕ) := [
  (1793071, 25, true, 42344), (1793885, 25, false, 42354), (1795321, 15, true, 42371),
  (1796829, 20, false, 42389), (1797762, 28, true, 42400), (1798690, 22, false, 42410),
  (1799628, 25, true, 42422), (1800731, 20, false, 42435), (1801855, 18, true, 42448),
  (1803049, 15, false, 42462), (1804350, 18, true, 42477), (1805458, 20, false, 42490),
  (1806434, 40, true, 42502), (1807648, 18, false, 42516), (1808896, 40, true, 42531),
  (1809663, 25, false, 42540), (1810530, 25, true, 42550), (1811802, 15, false, 42565),
  (1813142, 15, true, 42581), (1814451, 20, false, 42596), (1815519, 20, true, 42608),
  (1816549, 40, false, 42620), (1817330, 25, true, 42630), (1818505, 18, false, 42643),
  (1819700, 20, true, 42657), (1820747, 20, false, 42670)
]

private lemma afeB23_ok : checkAfeChunk afeB23 = true := rfl

private lemma zB23 : HasHardyZZeros ((1793071 : ℕ) / 1000) ((1820747 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB23_ok

private def afeB24 : List (ℕ × ℕ × Bool × ℕ) := [
  (1820747, 20, false, 42670), (1821867, 18, true, 42683), (1823097, 18, false, 42697),
  (1824418, 18, true, 42713), (1825530, 28, false, 42726), (1826399, 25, true, 42736),
  (1827502, 20, false, 42749), (1828417, 35, true, 42759), (1829348, 18, false, 42770),
  (1830884, 15, true, 42788), (1832355, 20, false, 42806), (1833129, 45, true, 42815),
  (1834071, 18, false, 42826), (1835303, 20, true, 42840), (1836355, 22, false, 42852),
  (1837457, 20, true, 42865), (1838364, 28, false, 42876), (1839496, 18, true, 42889),
  (1840837, 18, false, 42904), (1842107, 18, true, 42919), (1843279, 22, false, 42933),
  (1844216, 25, true, 42944), (1845088, 30, false, 42954), (1845979, 22, true, 42964),
  (1847342, 15, false, 42980), (1848527, 28, true, 42994)
]

private lemma afeB24_ok : checkAfeChunk afeB24 = true := rfl

private lemma zB24 : HasHardyZZeros ((1820747 : ℕ) / 1000) ((1848527 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB24_ok

private def afeB25 : List (ℕ × ℕ × Bool × ℕ) := [
  (1848527, 28, true, 42994), (1849662, 15, false, 43007), (1850960, 25, true, 43022),
  (1851872, 22, false, 43033), (1852931, 20, true, 43045), (1854120, 20, false, 43059),
  (1855187, 28, true, 43071), (1856032, 25, false, 43081), (1857055, 18, true, 43093),
  (1858496, 15, false, 43110), (1859913, 20, true, 43126), (1860918, 28, false, 43138),
  (1861751, 28, true, 43148), (1862838, 20, false, 43160), (1863890, 25, true, 43172),
  (1864912, 20, false, 43184), (1866102, 15, true, 43198), (1867398, 18, false, 43213),
  (1868396, 25, true, 43224), (1869564, 18, false, 43238), (1870869, 22, true, 43253),
  (1871877, 25, false, 43265), (1872653, 40, true, 43274), (1873769, 20, false, 43287),
  (1874711, 30, true, 43297), (1876114, 15, false, 43314)
]

private lemma afeB25_ok : checkAfeChunk afeB25 = true := rfl

private lemma zB25 : HasHardyZZeros ((1848527 : ℕ) / 1000) ((1876114 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB25_ok

private def afeB26 : List (ℕ × ℕ × Bool × ℕ) := [
  (1876114, 15, false, 43314), (1877512, 20, true, 43330), (1878530, 22, false, 43342),
  (1879572, 25, true, 43354), (1880374, 30, false, 43363), (1881552, 18, true, 43376),
  (1882810, 20, false, 43391), (1883708, 28, true, 43401), (1884722, 18, false, 43413),
  (1886126, 15, true, 43429), (1887393, 22, false, 43444), (1888374, 22, true, 43455),
  (1889503, 20, false, 43468), (1890479, 60, true, 43479), (1891252, 25, false, 43488),
  (1892333, 18, true, 43500), (1893713, 15, false, 43516), (1895071, 18, true, 43532),
  (1896097, 25, false, 43544), (1897050, 22, true, 43555), (1898172, 18, false, 43568),
  (1899359, 22, true, 43581), (1900289, 28, false, 43592), (1901298, 20, true, 43603),
  (1902394, 22, false, 43616), (1903512, 18, true, 43629)
]

private lemma afeB26_ok : checkAfeChunk afeB26 = true := rfl

private lemma zB26 : HasHardyZZeros ((1876114 : ℕ) / 1000) ((1903512 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB26_ok

private def afeB27 : List (ℕ × ℕ × Bool × ℕ) := [
  (1903512, 18, true, 43629), (1904895, 15, false, 43645), (1906325, 35, true, 43661),
  (1907002, 35, false, 43669), (1907939, 25, true, 43679), (1909001, 22, false, 43692),
  (1910099, 18, true, 43704), (1911219, 20, false, 43717), (1912444, 18, true, 43731),
  (1913708, 18, false, 43745), (1914703, 25, true, 43757), (1915832, 18, false, 43770),
  (1916976, 25, true, 43783), (1917991, 20, false, 43794), (1918997, 40, true, 43806),
  (1919647, 28, false, 43813), (1921128, 15, true, 43830), (1922573, 18, false, 43847),
  (1923629, 25, true, 43859), (1924644, 20, false, 43870), (1925673, 25, true, 43882),
  (1926546, 30, false, 43892), (1927699, 18, true, 43905), (1928899, 20, false, 43919),
  (1929873, 25, true, 43930), (1931085, 18, false, 43944)
]

private lemma afeB27_ok : checkAfeChunk afeB27 = true := rfl

private lemma zB27 : HasHardyZZeros ((1903512 : ℕ) / 1000) ((1931085 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB27_ok

private def afeB28 : List (ℕ × ℕ × Bool × ℕ) := [
  (1931085, 18, false, 43944), (1932318, 18, true, 43958), (1933491, 18, false, 43971),
  (1934638, 35, true, 43984), (1935468, 25, false, 43993), (1936446, 25, true, 44005),
  (1937475, 22, false, 44016), (1938564, 18, true, 44029), (1939918, 15, false, 44044),
  (1941357, 22, true, 44060), (1942228, 28, false, 44070), (1943039, 28, true, 44079),
  (1944261, 18, false, 44093), (1945499, 25, true, 44107), (1946301, 28, false, 44116),
  (1947330, 18, true, 44128), (1948529, 18, false, 44142), (1949800, 15, true, 44156),
  (1951100, 22, false, 44171), (1952128, 22, true, 44182), (1953149, 35, false, 44194),
  (1953982, 28, true, 44203), (1954913, 25, false, 44214), (1956159, 18, true, 44228),
  (1957508, 18, false, 44243), (1958583, 28, true, 44255)
]

private lemma afeB28_ok : checkAfeChunk afeB28 = true := rfl

private lemma zB28 : HasHardyZZeros ((1931085 : ℕ) / 1000) ((1958583 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB28_ok

private def afeB29 : List (ℕ × ℕ × Bool × ℕ) := [
  (1958583, 28, true, 44255), (1959636, 18, false, 44267), (1960842, 22, true, 44281),
  (1961797, 25, false, 44292), (1962928, 20, true, 44304), (1963989, 28, false, 44316),
  (1964918, 25, true, 44327), (1965785, 22, false, 44337), (1967295, 15, true, 44354),
  (1968730, 28, false, 44370), (1969612, 22, true, 44380), (1970582, 35, false, 44391),
  (1971469, 22, true, 44401), (1972575, 20, false, 44413), (1973765, 20, true, 44427),
  (1974751, 25, false, 44438), (1976021, 15, true, 44452), (1977222, 80, false, 44465),
  (1978191, 18, true, 44476), (1979430, 18, false, 44490), (1980613, 35, true, 44504),
  (1981371, 30, false, 44512), (1982253, 25, true, 44522), (1983356, 18, false, 44534),
  (1984670, 15, true, 44549), (1986020, 18, false, 44564)
]

private lemma afeB29_ok : checkAfeChunk afeB29 = true := rfl

private lemma zB29 : HasHardyZZeros ((1958583 : ℕ) / 1000) ((1986020 : ℕ) / 1000) 25 :=
  zeros_of_afe_chunk rfl afeB29_ok

private def afeB30 : List (ℕ × ℕ × Bool × ℕ) := [
  (1986020, 18, false, 44564), (1987204, 22, true, 44578), (1988062, 40, false, 44587),
  (1989050, 20, true, 44598), (1990091, 25, false, 44610), (1991239, 18, true, 44623),
  (1992393, 25, false, 44636), (1993222, 25, true, 44645), (1994453, 15, false, 44659),
  (1995819, 18, true, 44674), (1997063, 30, false, 44688), (1997881, 28, true, 44697),
  (1998912, 22, false, 44709), (1999944, 28, true, 44720), (2000708, 35, false, 44729),
  (2002500, 18, true, 44749)
]

private lemma afeB30_ok : checkAfeChunk afeB30 = true := rfl

private lemma zB30 : HasHardyZZeros ((1986020 : ℕ) / 1000) ((2002500 : ℕ) / 1000) 15 :=
  zeros_of_afe_chunk rfl afeB30_ok

/-- 740 distinct zeros of `hardyZ` in the open interval `(1158889 / 1000, 4005 / 2)`. -/
theorem tableB_hardyZ_zeros :
    ∃ zs : Finset ℝ, zs.card = 740 ∧
      ∀ t ∈ zs, (1158889 / 1000 : ℝ) < t ∧ t < (4005 / 2 : ℝ) ∧ hardyZ t = 0 := by
  have h : HasHardyZZeros ((1158889 : ℕ) / 1000) ((2002500 : ℕ) / 1000) 740 :=
    merge_zero_sets
      (merge_zero_sets
        (merge_zero_sets
          (merge_zero_sets zB01 (merge_zero_sets zB02 zB03))
          (merge_zero_sets (merge_zero_sets zB04 zB05) (merge_zero_sets zB06 zB07)))
        (merge_zero_sets
          (merge_zero_sets (merge_zero_sets zB08 zB09) (merge_zero_sets zB10 zB11))
          (merge_zero_sets (merge_zero_sets zB12 zB13) (merge_zero_sets zB14 zB15))))
      (merge_zero_sets
        (merge_zero_sets
          (merge_zero_sets zB16 (merge_zero_sets zB17 zB18))
          (merge_zero_sets (merge_zero_sets zB19 zB20) (merge_zero_sets zB21 zB22)))
        (merge_zero_sets
          (merge_zero_sets (merge_zero_sets zB23 zB24) (merge_zero_sets zB25 zB26))
          (merge_zero_sets (merge_zero_sets zB27 zB28) (merge_zero_sets zB29 zB30))))
  obtain ⟨_, zs, hcard, hmem⟩ := h
  refine ⟨zs, hcard, fun t ht ↦ ?_⟩
  have := hmem t ht
  norm_num at this ⊢
  exact this

end Nat.ExplicitPrimeAbundancy
