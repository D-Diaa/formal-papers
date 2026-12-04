module

public import PaperLib.NumberTheory.Jacobsthal.Basic

import PaperLib.NumberTheory.Jacobsthal.CoveringDuality

/-!
# Critical-Rank Odd Jacobsthal Covering Bound ($k = 22$, $L = 108$)

This module certifies the reflection-pruned linear-programming dual covering refutation at the
Hajdu–Saradha critical threshold $k = 22$, $L = 108 = h_{23} / 2$ (where $r = 23$ is the largest
rank satisfying $H(r) = j(P_r)$ before the $r = 24$ disproof $H(24) = 236 > 234 = j(P_{24})$).

## Main declarations

- `Nat.jacobsthal_odd_le_108_of_omega_eq_22`: for odd $m \ge 1$ with $\omega(m) = 22$,
  `jacobsthal m ≤ 108`.
-/

@[expose] public section

open scoped ArithmeticFunction.omega

namespace Nat

/-! ### Odd Covering Refutation for `k = 22`, `L = 108` -/
private def ps_22_108_3 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, false, Nat.sub (Nat.pow 8192 23) 1, 0, 2),
   (29, false, Nat.sub (Nat.pow 8192 29) 1, 0, 2),
   (31, false, Nat.sub (Nat.pow 8192 31) 1, 0, 2),
   (37, false, Nat.sub (Nat.pow 8192 37) 1, 0, 3),
   (41, false, Nat.sub (Nat.pow 8192 41) 1, 0, 3),
   (43, false, Nat.sub (Nat.pow 8192 43) 1, 0, 3),
   (47, false, Nat.sub (Nat.pow 8192 47) 1, 0, 3),
   (53, false, Nat.sub (Nat.pow 8192 53) 1, 0, 4),
   (59, true, Nat.pow 8192 59, Nat.pow 8192 49, 4),
   (61, true, Nat.pow 8192 61, Nat.pow 8192 47, 3),
   (67, true, Nat.pow 8192 67, Nat.pow 8192 41, 3),
   (71, true, Nat.pow 8192 71, Nat.pow 8192 37, 3),
   (73, true, Nat.pow 8192 73, Nat.pow 8192 35, 3),
   (79, true, Nat.pow 8192 79, Nat.pow 8192 29, 2),
   (83, true, Nat.pow 8192 83, Nat.pow 8192 25, 2),
   (89, true, Nat.pow 8192 89, Nat.pow 8192 19, 2),
   (97, true, Nat.pow 8192 97, Nat.pow 8192 11, 1),
   (101, true, Nat.pow 8192 101, Nat.pow 8192 7, 1),
   (103, true, Nat.pow 8192 103, Nat.pow 8192 5, 1),
   (107, true, Nat.pow 8192 107, Nat.pow 8192 1, 1)]
private def ps_22_108_2 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1) :: ps_22_108_3
private def ps_22_108_1 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1) :: ps_22_108_2
private def ps_22_108_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1) :: ps_22_108_1
private lemma ps_eq_22_108_0 : ps_22_108_0 = primeSpecsFrom 108 0 := rfl
private lemma ps_eq_22_108_1 : ps_22_108_1 = primeSpecsFrom 108 1 := rfl
private lemma ps_eq_22_108_2 : ps_22_108_2 = primeSpecsFrom 108 2 := rfl
private lemma ps_eq_22_108_3 : ps_22_108_3 = primeSpecsFrom 108 3 := rfl
private def u_s22 : List ℕ := List.range 108
private lemma hu_s22 :
    u_s22.Nodup ∧ (∀ x ∈ u_s22, x < 108) ∧
      ((false : Bool) = true ∨ ∀ x ∈ u_s22, 108 - 1 - x ∈ u_s22) :=
  nodup_lt_sym_range 108
private def u_s22_0 : List ℕ := filterNotResU 3 0 u_s22
private lemma hu_s22_0 :
    u_s22_0.Nodup ∧ (∀ x ∈ u_s22_0, x < 108) ∧
      ((false || Nat.ble (0 + 1) ((108 - 1 - 0) % 3)) = true ∨
        ∀ x ∈ u_s22_0, 108 - 1 - x ∈ u_s22_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22 (Or.inr (Nat.ble_eq.mp rfl))
private def u_s22_0_0 : List ℕ := filterNotResU 5 0 u_s22_0
private lemma hu_s22_0_0 :
    u_s22_0_0.Nodup ∧ (∀ x ∈ u_s22_0_0, x < 108) ∧
      ((true || Nat.ble (0 + 1) ((108 - 1 - 0) % 5)) = true ∨
        ∀ x ∈ u_s22_0_0, 108 - 1 - x ∈ u_s22_0_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0 (Or.inl rfl)
private def cert_s22_0_0 : CoverCert :=
  .b 15 (Nat.add 0x1d0839ce8421294a52a5a94c5ad4c6294b529494a5094a4e741ce731cc6314c5 (Nat.mul
    0xa42a0c64 (Nat.pow 65536 16))) [.l 15
    0xa6298c7420e82a5295a5695b58d6296c6b14b6a94b5294a3a12541cc7318c4, .l 31
    0xb5356f7ba308c69495675a5710d6b97ce71aae2f6a42b394e0f8b9ed6314b, .b 15
    0x63210641d09421285a54c629a9635ab6ad6c5a18a4212b41cc7418e329885 [.i, .b 15
    0x394e7321074250b4ad4c52d2b6b1ac4b18b5ad49524e8420e521ca6 [.i, .i, .i, .i, .i, .i, .l 15
    0x399263a0e549d285254a52d6a6390a5a54e39d67498e7220a6, .i, .i, .i, .i, .i, .i] (.i), .i,
    .i, .l 31 0x4adea84e518d234ad2b7a66d7e62bbadb15bda729d24f8b9b04adec, .l 31
    0x6bdec935ef8be32a4ef7c3adacdf17adef88c67482e108b1f15adcb, .l 15
    0x29ce731d0749cea52d4b5296c6b58c62d8b62d4a4a92842085398c6, .l 31
    0x739ee835ef93a8ea66b7bdeb8cdf55c5acfbd6537ba0d82d688358a, .b 15
    0x399273a528524ea42d2e629e95bd8b6316b3a927531063a0a71a086 [.i, .i, .i, .i, .l 31
    0x41cf83a568d2afb6e7adcb91dfb34cceb37c2577b9ac6a1c8, .i, .i, .i, .l 15
    0x631d07419094a52a529896316c5298b525294250541ce839c86, .i, .l 15
    0x4112839d07421285292a621ac5a96b72547529244a0a739ce7, .i, .l 15
    0x318e939d074a128425685ad8a5292a5b14842107420c62a4c5] (.i), .l 31
    0xb63a116c5b385213b56979df19c6a77cd1fac52329420e6bda97454a, .i] (.i), .b 15
    0xa439504498e94a1265256961d4b4a96d5298b525094a14b320c7394c929903 [.b 15
    0x52a0c839cc849d0a4a92b5a18c5b18d6316b4ad2a5212741ce63a0c6 [.i, .i, .i, .i, .i, .l 15
    0x198e7420c741d084a54a3296d5ad4c5b12c5ad2841cc739d06, .i, .i, .i, .i, .i, .i] (.i), .b
    15 0x29505489444a8c92a94b4b16c4ada9535aa52149531453a0a6510a9 [.l 31
    0x69d4f74631755938c296e6e97b4e98d59b1b42757bd6a8a970, .l 31
    0x82a0a8391093a71c42ef7627cb5ab5bda98946778556f9356f, .l 15
    0x39ca73a0e839d495212b3994b5ad4852d485250a3a0e7398a5, .l 15
    0x31ce83a0cb499a65358a5ad2d52d0e528c95296b3a0c6410a7, .i, .i, .b 15
    0x10a92a58442ca92252b6a9896a16d7254752de932866510ca [.i, .l 31
    0x4a1cfbadef449f3abed7cdad7dd7b5a47d89ce107c9ac, .i, .i, .i, .i, .i, .i, .l 31
    0x32a6ca5992bba8c9df5ad4f32b73136c7718492ca1e11, .i, .l 31
    0x299156aa88d5939d71edc795e7bd6c36bba3ecaba1b5, .i, .l 31
    0x1cd056d53b364dacef7dd34dcfe768573ca3aad9a975, .i, .i] (.i), .i, .l 31
    0xd339cf7b1d565613a4ad6b5717bdef2bba767c6537c1d35318b, .l 31
    0xe2c1b27c1928b2918c2da9d7518d2f5b4e347c26ea31ce82111, .l 31
    0xa53dae7c5b35ce54a4e988dab7be313742d6a522e6b9918258d, .i, .i] (.i), .l 31
    0xb63970641b0749909c694b52b76f2d8ceaf794eb39ca7174571721ad, .l 31
    0x2076ae2e94e718c9b5946b6bd2d5bceb5b4e14a5a307b6af8bd8e4358f, .l 31
    0xe33dcb746529bdd584e55b52b5a72b5b57169d2749520b841ee7362e, .l 31
    0xe2b5ce5ba749c996957168d317d6e95d6254a4ab195e316be31531eb, .i, .i, .l 15
    0x439ce841ceb3a14842d2a5a0cb62d4a4b16b4ad2851d0a518c4318e6, .l 15
    0xc1394e73a10849d284a52a3a92b4b14b59d4a4a92b4a0e731cc841ce7, .l 15
    0xe2398e639d093a52a4294c4a58a5a96c5296b529084a92739cc729ce7] (.i), .b 15
    0xe4224e5498ca49ce76310a5a56b6b56b5b189624eb429682a4c84948822086 [.i, .l 31
    0xb62e2f5c9d09461994e77cd678d6adbbe6b4852b1841cf7ca094b5ad, .l 15
    0x529926418e9418c93a52b52dab5298e5294a4a9094a4c949d29314c7, .l 15
    0xa6320e741d08425284294a5254a5a96b4254a5250949907424e639c86, .l 15
    0x429cc34a128325494a92a52d6c62d8d4a94a4a52949cc93a0c6320c7, .b 15
    0x49129228c65a8c76312a4ad4f7a94b5a58a6196b315254a4691a067 [.l 15
    0x390e73a0c85212a5a56b5318d529aa59d28430e921d4431ca6, .i, .i, .l 31
    0x3bd6a8c26f72eb486675de2f8c76588e27493acd849105412f, .i, .i, .i, .i, .l 15
    0x246a48d66231076a9295a9ef629a85a1cc5988932d245a066, .i, .i, .i, .i] (.i), .l 31
    0xf6adf15b61183a52b4a1badf19bdef9bd72faddd49522c83d4c7418e, .l 15
    0x6418e639d073a5494292a5a96c5ad4b5ad2a529483a1074a4e629cc7, .l 15
    0x63a0e84a128424e95a52a625296318a5a9484a5284a0c84210631ca6, .l 31
    0x1a863d8e735f39ce337ced4b5af4adabab4db8a4e8f8cdb19b96d73d6f, .i] (.i), .b 15
    0xa4294e63a0e7420e95a8e95312b6316c5318b3b12a5a10a420e839ce831ce5 [.l 31
    0xd5b2107b58f83e349d6b5cd2b4b5318bddd39ce349c20d8a20e7398b, .l 15
    0x7298c62a1264a5064ad484b12c52dca531666256942106410c5498c7, .i, .i, .i, .l 15
    0x621cc739cc9424ea5252a5b18d5b1cb5b0ea4ad49424e7320c8398e4, .i, .i, .l 15
    0x531507420e839d275212c69d4d5256b52d496252951d45498e5420e6, .b 15
    0x5198a83a4c84192b59d2a4b18d62d8e599a95352a3a0e841d0831d05 [.i, .i, .l 15
    0x3190939ca73a1274a12e5ad286318c629284210749928420e5, .i, .l 15
    0x8320e841cc831949521495a56a5b1665a0ec41ce849905418e3, .i, .i, .l 15
    0x621cc6419053210a3a1495a9aa5a94c3258b4a4e8514e839d04, .i, .i, .b 15
    0x19867324a73a16941d4c5b98c6b4cc3b18961ce839908320e7 [.i, .i, .i, .i, .i, .i, .i, .i,
    .i, .i, .i, .i, .i, .i, .i] (.i), .i, .i] (.i), .l 31
    0x165735d06b9717ca139cad69d6f6b6ed7b4ab4a5af37c5d16418e6be0d] (.i), .l 31
    0x1296b58d545d07ca929d692c6335c4b3896f168d693a4e4fa463173dcd72d89] (.i)
private lemma ref_s22_0_0 : OddCoverRefuted ps_22_108_2 u_s22_0_0 20 := by
  rw [ps_eq_22_108_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_0
    (rfl : verifyCert 7 cert_s22_0_0 108 ps_22_108_2 u_s22_0_0
      20 true 0 [] = true)
private def u_s22_0_1 : List ℕ := filterNotResU 5 1 u_s22_0
private lemma hu_s22_0_1 :
    u_s22_0_1.Nodup ∧ (∀ x ∈ u_s22_0_1, x < 108) ∧
      ((true || Nat.ble (1 + 1) ((108 - 1 - 1) % 5)) = true ∨
        ∀ x ∈ u_s22_0_1, 108 - 1 - x ∈ u_s22_0_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0 (Or.inl rfl)
private def u_s22_0_1_0 : List ℕ := filterNotResU 7 0 u_s22_0_1
private lemma hu_s22_0_1_0 :
    u_s22_0_1_0.Nodup ∧ (∀ x ∈ u_s22_0_1_0, x < 108) ∧
      ((true || Nat.ble (0 + 1) ((108 - 1 - 0) % 7)) = true ∨
        ∀ x ∈ u_s22_0_1_0, 108 - 1 - x ∈ u_s22_0_1_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_1 (Or.inl rfl)
private def cert_s22_0_1_0 : CoverCert :=
  .b 15 0x4394e6321084992a5a5494ad8d5b1c96b1cc6a52c4a58a4250a2a0c739864 [.i, .l 15
    0x2a08439d083a12a3a9085a9ca6a96c62d8952d0a41d0929ca8414c2, .i, .l 31
    0xd8b9ef5ca0ea42159daafb5f18c4b19ce633b4676a4e327b9b082d67, .i, .i, .i, .c 2, .l 31
    0x358c6360f94a72b4e78d66f7c6e1be6b7295a93cd2547ca2b6b08a, .l 31
    0xc83daf646318421595ad1cd6f7d46d5ae217a4df29c6cf6b9d17296b, .i] (.i)
private lemma ref_s22_0_1_0 : OddCoverRefuted ps_22_108_3 u_s22_0_1_0 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1_0
    (rfl : verifyCert 4 cert_s22_0_1_0 108 ps_22_108_3 u_s22_0_1_0
      19 true 0 [] = true)
private def u_s22_0_1_1 : List ℕ := filterNotResU 7 1 u_s22_0_1
private lemma hu_s22_0_1_1 :
    u_s22_0_1_1.Nodup ∧ (∀ x ∈ u_s22_0_1_1, x < 108) ∧
      ((true || Nat.ble (1 + 1) ((108 - 1 - 1) % 7)) = true ∨
        ∀ x ∈ u_s22_0_1_1, 108 - 1 - x ∈ u_s22_0_1_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_1 (Or.inl rfl)
private def cert_s22_0_1_1 : CoverCert :=
  .b 15 0x6298c631cc7329084a92a3b16b5b14c6310b5a54a525283a508498e5294a2 [.b 15
    0x72a0a71a0c94a14a52ccc5ad8d629896256b524e94a4c8498c7314c2 [.i, .i, .i, .i, .i, .i, .i,
    .i, .i, .i, .l 15 0x731ce7221084a94a5a88c529ac6316a529494212832106214e1, .i, .i] (.i),
    .l 31 0x6ad514c98e94ab1ace6fc5f7ac6276a6f75cced783e0c949ee63164, .l 31
    0x7396c8362b8bab6b5ad5adb58f6738cbf7aa5e53a3e0e8b630528ea, .b 15
    0x314c731505415475ad2a2b18b5ad8c621694a969421264a0e429083 [.l 31
    0x64dae2ca319ce988b775c6717b62b3847149c1f263dee7a9aa, .l 15
    0x6418a7321254a8ea4290c4a98c5312c5252939d473a506298a8, .i, .l 15
    0x29ca9224e63996742ccb6354c5bd4c52d6c2a1663290849502, .l 15
    0x31ce6310c73a9493b0ec5adcd731ab5294a628c8518c939482, .l 31
    0x639eda29d1746159d2bacd7329df5bac6719c6524ba3183589, .i, .l 15
    0x3990721d073a14c51d855354c62d6d4a90a420c741d09418a4, .i, .l 15
    0x6420c7424a84a129619694350c6318a42d4a3a52532cc7394a1, .b 15
    0x20a7418c83a1895b0eb2398c5356b5990a59d063a4e811863 [.l 15
    0x520e92994742d4b5a1495ad6e629a84a5683216629c85, .l 31
    0x849875d613a61f39c63b85ad7a6e148be4e7de6c435ac, .b 15
    0xe7514e8325885b0cc731ab7ad6852d6841ce548ce3 [.i, .i, .l 15
    0x24c7324e95ad2c3a1aa5b52b52d27498e851104, .i, .i, .i, .i, .l 31
    0x635ab8cab7a46b27e298e5a93a6233ac2539b92c, .l 15
    0x1d2539d095258a3b1cd53dee4a12a4a4e559086, .l 31
    0x6b58d5c616bedd6aee72b7ad3ace9393e358258a, .l 31
    0x39fc6caabcd5f7b6bfbf4297ad39b9c1ceb264a, .i] (.i), .i, .l 15
    0x24e8418692b12d5a5096ad885a986434c731d2638ca7, .l 15
    0x4990831ce75a129525ca4a18b5b129429474a148310c8, .i, .l 15
    0x841cc629ce939ce94b12c4b56a52529520e842ce729cc6, .i, .i, .i, .i, .l 31
    0x74dc95c23374e6db5b33acf39a5e768d2307da514b9cc] (.i), .i, .l 15
    0x5398c341d073216849d8a5392c5316d5a52a3a12531d0831104] (.i), .l 31
    0x831705d17465a3386671d57399df7666f73c5a3683a328d2105292e, .l 31
    0x6adcd4c57284a73aceae9e2b6be355b62b0952729524d8417073968, .l 31
    0x104b5ee7ca4c956f7b5257b7718beaf97eb1395af28d6af841aa6b526, .l 31
    0x4258e6adae8ce54a4aafc571ee677bbef7aa5ef58c68f7466b6316f, .l 31
    0xd72d8d739cdaca94a5ab8adaf9c6f94e6276b5a91a46329bdc95bd2a, .i, .l 15
    0x5320e641d275250b5a1685b14b5b10b4b1493a549424e64a08931882] (.i)
private lemma ref_s22_0_1_1 : OddCoverRefuted ps_22_108_3 u_s22_0_1_1 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1_1
    (rfl : verifyCert 7 cert_s22_0_1_1 108 ps_22_108_3 u_s22_0_1_1
      19 true 0 [] = true)
private def u_s22_0_1_2 : List ℕ := filterNotResU 7 2 u_s22_0_1
private lemma hu_s22_0_1_2 :
    u_s22_0_1_2.Nodup ∧ (∀ x ∈ u_s22_0_1_2, x < 108) ∧
      ((true || Nat.ble (2 + 1) ((108 - 1 - 2) % 7)) = true ∨
        ∀ x ∈ u_s22_0_1_2, 108 - 1 - x ∈ u_s22_0_1_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_1 (Or.inl rfl)
private def cert_s22_0_1_2 : CoverCert :=
  .b 15 0x30d042a0e64950b4a1475310c6316c73d8b5b169630e93a567324a741087 [.l 31
    0x7314a7c62f54634b5217a677db6397b571dace788426e7cd6f9a9cb, .i, .i, .l 31
    0x7b5cc6520ca42378d7119dfdaaeabdde6d8bc2f19d67082dee7b50c, .l 31
    0x31ab742105c27384e51a5717d735895f78bdb3594a5493e70849cc, .l 31
    0x392d6c22e8be34adad46def9c6afec5b59a5a55c56b0939eb83e0d, .b 15
    0x1cc5198e64294a3ad496ad8c635ae6316f4ad894a129418c8394a8 [.i, .l 15
    0x150431c895a90a531895ad4b6b9ca5a52a3a1483a86631cc5, .i, .i, .i, .i, .i, .l 31
    0x18b6360a9d610b6617b7714c6b5aa6f508467093ded7454e, .l 31
    0x29704c64aa46b59da54af337ae35ac66d29c2959bdcc8c112, .i, .l 15
    0x1905320e84212a5292c52dab735cb5b1693a5283a0e5418c5, .l 15
    0xc72190749d6a5a4cc4bd6d635ac53d4b6212b320c9414a9] (.i), .b 15
    0xe2489082a4875aced4b0eb5296f7ad4959d8d4194b3154442448 [.i, .l 15
    0x14a63288941d89429685354b7b1485acea51d2a4a4c539c87, .i, .l 15
    0x188819ca939d6b3b0e95b14f7a4ca6254c4212b3216441c88, .l 31
    0x22889a726d98fa532decbbbc6bbfc3fd2b618d85d9433286, .i, .i, .l 31
    0x16a3cdc2a37507d23797ad6fef97d763ab56588b28e83cf0, .l 15
    0x18c719d04524ec4a5675a98a421cd5ad484ace949ce829866, .l 15
    0x10a82a8e45190b4256a4b56b5b9ac4ad8a6290939523320a7, .l 31
    0x38f14460c6cab6be6588df75af7d5b6a8fbc1b1c36534d10b, .i, .b 15
    0x55110a2a4865ad8851d8b63deb5a90a6a52b219444a469 [.b 15
    0x95912b2a4aa629666298f7a9693ad29611624a88a [.i, .i, .i, .i, .l 15
    0x1263a4a93252c79d4a4b9aa49de951ce44a0a9, .i, .l 31
    0x4a49845f3a4ebf862d5dd2b58feafc422e7bd6e, .b 15 0xa5912b4996d5198a63dea620e94b0ab4a889
    [.l 15 0x29083a10962de75a94d4b107725873a106, .b 15 0xa5a56932da76a96f7a9884258552549 [.l
    15 0x25675198d32dcf7b1a9431c54a52a, .l 15 0x3149520ec521cc63dec59d0b2250a, .l 31
    0x52d4bd57ee37b5b7ff49ae69ace53, .l 15 0x21483a8eb3bd8e7bdcb421674a10a, .b 15
    0x21495acac2bd2f7a54a32de562949 [.i, .i, .b 15 0x85258b411e97bd6b329e66ad69 [.i, .i, .i,
    .l 15 0x20ea41d0f43de85ad675a107, .b 15 0x2149631254bdeb419e772d49 [.l 15
    0x7399882a5ef4a9c95314a, .i, .l 15 0x7525ca519ef520cd3b128] (.i), .i] (.i), .l 15
    0x86216a33cce53d6b4214e5a96a, .l 15 0x84a52b69dab7b14b3adc65b54c] (.i)] (.i), .l 15
    0x28c741d0b4b90a529aa5a0ed4ad2741d08, .i, .l 15 0x2505321074b8ea535ca5a4cf524e93a0c7,
    .i, .i, .i] (.i), .l 15 0x24e63a50842d4a7a18b5354a4a1e93a508418c8, .i, .i] (.i), .l 15
    0x2123418e93216a629c75a98f6252f5a12a3a1453a069, .l 15
    0xa22525414cb529e859def529687b54959d4542089, .i, .l 15
    0x109218c829d4b5a9a75adef4a549734e96190b21923, .i, .i, .i, .i, .l 15
    0x143418a941d6b42da86296e6ad2762928520c931869, .i, .l 15
    0xc8221255156a635e85a54f799487a52b315253a48a, .l 15
    0x1d2441cc931d4a621ec4b5cc5290e5a52c4254532469] (.i)] (.i), .b 15
    0x20a8318e729d494a92a6290f6b1cd6b54b62d8b524e84a52431884 [.i, .l 15
    0x1ce639d064292852d2a5ad6b6b1eb5ad49429494210529cc3, .i, .l 31
    0x2d904c20d7c653a4692adaf8c6655b6a73956929c2467c56f, .l 15
    0x1063950731d075250a429cc6318b429aa4a16a32109318e5, .i, .i, .i, .i, .i, .i, .i, .l 15
    0xe9298c931ce849d2a43d6b6b5ac5394b4a5495210641c87] (.i), .l 31
    0x6b1b08c5926ca34a5ad6b4f19a6756a5b17abe51a4e526c9b193d68, .l 15
    0x298c849d283a5494a94a5ad6e6b16c7316c4290941ce93a106418a5] (.i)
private lemma ref_s22_0_1_2 : OddCoverRefuted ps_22_108_3 u_s22_0_1_2 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1_2
    (rfl : verifyCert 12 cert_s22_0_1_2 108 ps_22_108_3 u_s22_0_1_2
      19 true 0 [] = true)
private def u_s22_0_1_3 : List ℕ := filterNotResU 7 3 u_s22_0_1
private lemma hu_s22_0_1_3 :
    u_s22_0_1_3.Nodup ∧ (∀ x ∈ u_s22_0_1_3, x < 108) ∧
      ((true || Nat.ble (3 + 1) ((108 - 1 - 3) % 7)) = true ∨
        ∀ x ∈ u_s22_0_1_3, 108 - 1 - x ∈ u_s22_0_1_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_1 (Or.inl rfl)
private def cert_s22_0_1_3 : CoverCert :=
  .b 15 0x529cc6398c8325484a50952d8a535675ad896256a521484a0e741ce6390a6 [.b 15
    0x294e531ce6525474a50a5b12a61d4b5b12a528ea3252649505394a6 [.l 15
    0x64110632529425493ad4a5318b4ad2b4a9284990939d06388c5, .b 15
    0x18a8311064a5684252c6250c5298c529275194932ce639486 [.l 31
    0x81a48441b1e3dcfc7252ddb1fd66aebbaf66de6f9308d, .i, .l 31
    0x324b8bdf4addafb5f97cea9ddd2d5b46ee6d15853ce9, .i, .i, .i, .i, .i, .i, .i, .i, .b 15
    0x18a73a50b4b509429ae3b12c5a969420ca519c531046 [.i, .i, .i, .i, .b 15
    0x14c7521676a14a4b1ab4ad4a520e7424ce29848 [.i, .i, .i, .l 15
    0x298e659d654a52c52568729294290d3a088, .i, .b 15 0x2a1885a1684312d7218c51ce6520cf19c87
    [.i, .i, .l 15 0x63ad475a56a4b56872507324c8618c8, .i, .i, .l 31
    0x10b3a90aca1397731dda0f8529f4bd6f, .i] (.i), .i, .l 31
    0x792dec7bb90b46f4d5691be270abeb17b0b2, .i] (.i), .i, .i, .l 15
    0x2952642ceb41d6b6a94c5294b52cc741cc931ca7, .i, .i, .i, .i, .l 31
    0x52a517473963ab8e3eb4c72b8a3976b336a8bd26] (.i), .l 31
    0xb541af73293dc5f69ca79957189daf1ac6316d62e7310c, .b 15
    0x1ca8428e94210a631eb6354d6ad6a5150932165414a7 [.i, .i, .i, .i, .l 15
    0x3a1074196c41d6b5316b43508520ea4254b29cc6, .i, .i, .l 15
    0x39ce74294842d6b4ad4b6b14a51d0942108410e6, .b 15
    0x1d075216942dae7b1ad4a5ab5292932183394a7 [.i, .i, .l 15
    0x39ce661d6a5ad2a621aa6a928424eb2a507, .i, .i, .l 15
    0x63192769d2b62588521c95a1084a5663a108, .i, .l 15
    0x7325287210b5254d5a5a95a9464a14741927, .b 15 0x3a0eb3a50b63dec6b92d629494a183414a7 [.l
    15 0xc63210a3b58c6a569731494a5484a509, .i, .i, .l 31
    0x1cf63e9285294cdf36e56d58ced084211, .l 15 0xc831d494a5cc5b58d6ad2b4a94a3a528, .l 31
    0xd8ba8f8db3ffeb1f8d6748c25771534, .l 15 0x1092a1084a5884b12d6a94b5a56a420e6, .i] (.i)]
    (.i), .i, .i, .l 15 0x394e729da73b10c4ad6b7b92a4b0e942927418c4] (.i), .l 31
    0xb6c1b27ae73e41f0ada94c4ab894acf92def756b08314c] (.i), .l 31
    0xc739af6be53b45f5abf189d2b9c56f3ac2527da306422a8396c, .l 15
    0x439ce731d0a3a94842d8b5356b6ad6d525694210741ce540cc5, .l 15
    0x288c639d0b4252922d2d4316c5a96a5bd2861d0c39d0739cc6, .i, .l 31
    0x5b1ee7ce379c5d7ac733bc6d9b622fbc7b4ab61553a0c7220b, .l 15
    0x315033210a41d492b56b5296b5b5eb5a149328e841ce820cc4, .l 31
    0x105458f6ce35bc9f79aad9ddaf6bd696b66adb42114b58e799a5, .l 15
    0x629cc8398e839d455a96a5b58a6256b5250b4212639ce549524, .l 31
    0xd43e4e7b1f09d2d59aef7ce7b6cc735ad69393a2e8c14f6a547, .l 31
    0x9141906c5f38c6708e2d885278a63379de5363e8f841ef701ec, .l 15
    0x5295463a92841d4a2b14c6b16d52d2b42949499682a0e628cc6] (.i), .b 15
    0x310a7399094a9685a1ac62dae69dcd52dca5a5474212731ce7390a5 [.i, .l 15
    0x20a539ce84ad8c4358d4b1ae6ad4b7294a39d283a0e839885, .i, .l 31
    0x4aa4d5c6ad8da117e6f6d6eb9cd2f9cc5f5a3e516c9cd925a5, .l 15
    0x28cc8324e7521484a5a96ad6b6294c4a58a51ce729d063a0e5, .l 15
    0x30ca831d07429284ad2a6316d528cd52d2a41d0a39d0739ce6, .l 31
    0x635737ca30946748d7198e6f7cd256b5a1394211841cd735a7, .i, .i, .i, .i, .i, .i] (.i), .l
    31 0x6a98d8b1d28ca0fad297bd778e669a85f36cd6f48c66eabdce6c48f, .b 15
    0x539cc9399084a94a4a9466316c6314c52d8b525684a90a39906400c3 [.i, .i, .i, .i, .i, .i, .i,
    .i, .i, .i, .i, .i, .i] (.i), .l 15
    0x318a63214832d086256b69d8b635875b56a5a56a425674210839ca7, .l 31
    0xb741ad6c1f17ca3493ad79b6dac4b33a5e509d26f946f283d8c4bd4b, .l 31
    0x1aa839916c211a4a55a46b9ad29bd32f79e2958ce13a4e6e8b5ad829ab, .l 31
    0x59e1373deeb427694e72ceb18feadaa537db4eb193e906320f7a16e, .l 15
    0x220c6418a74a5484a96d6294c7298b5318b625674a94849ca7490c6, .l 15
    0x619cc73a1273a12a4a9095a94c5312b5ad4a4a8e94292942105414e6, .l 31
    0xc3420d7b2329ce989cab4e5ed9eaed9a4eb7a562b9c60c92e4983187] (.i)
private lemma ref_s22_0_1_3 : OddCoverRefuted ps_22_108_3 u_s22_0_1_3 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1_3
    (rfl : verifyCert 9 cert_s22_0_1_3 108 ps_22_108_3 u_s22_0_1_3
      19 true 0 [] = true)
private def u_s22_0_1_4 : List ℕ := filterNotResU 7 4 u_s22_0_1
private lemma hu_s22_0_1_4 :
    u_s22_0_1_4.Nodup ∧ (∀ x ∈ u_s22_0_1_4, x < 108) ∧
      ((true || Nat.ble (4 + 1) ((108 - 1 - 4) % 7)) = true ∨
        ∀ x ∈ u_s22_0_1_4, 108 - 1 - x ∈ u_s22_0_1_4) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_1 (Or.inl rfl)
private def cert_s22_0_1_4 : CoverCert :=
  .b 15 0x3314a631ce83a1494a94b52d8b5356e6b16d5ad6a5290a4a528424e7414c7 [.l 31
    0xc6398c64a317ca92a4ef6c5ed5d6334a5617a4df3845ef8458d89daf, .i, .i, .l 15
    0x4318a7399084212a4b14752d695ad8b5ad695ad285212742107318c5, .l 31
    0x3b8ee4c5ec84e909c5d6c5715dfe92fd71bb5a95a4eaf9d98faa9d3, .l 31
    0x62a4a72a2d83a318d2b0a5352cdb17a5af4b667094a7273e2e7bdcc, .l 15
    0x290e721d284a92b52d6a6ad8c6b1cc5318b5314a4a5073a0c6318a6, .l 15
    0x314a839907398c94a10a4ad4b5a98b5258b5a5494a4e639d253a4c9, .i, .i, .i] (.i)
private lemma ref_s22_0_1_4 : OddCoverRefuted ps_22_108_3 u_s22_0_1_4 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1_4
    (rfl : verifyCert 4 cert_s22_0_1_4 108 ps_22_108_3 u_s22_0_1_4
      19 true 0 [] = true)
private def u_s22_0_1_5 : List ℕ := filterNotResU 7 5 u_s22_0_1
private lemma hu_s22_0_1_5 :
    u_s22_0_1_5.Nodup ∧ (∀ x ∈ u_s22_0_1_5, x < 108) ∧
      ((true || Nat.ble (5 + 1) ((108 - 1 - 5) % 7)) = true ∨
        ∀ x ∈ u_s22_0_1_5, 108 - 1 - x ∈ u_s22_0_1_5) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_1 (Or.inl rfl)
private def cert_s22_0_1_5 : CoverCert :=
  .l 31 0x952dad63a0c7ca728d6b4bdb38d6b3ae721ac62b6bd6b594a5283dee6ad8a
private lemma ref_s22_0_1_5 : OddCoverRefuted ps_22_108_3 u_s22_0_1_5 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1_5
    (rfl : verifyCert 3 cert_s22_0_1_5 108 ps_22_108_3 u_s22_0_1_5
      19 true 0 [] = true)
private def u_s22_0_1_6 : List ℕ := filterNotResU 7 6 u_s22_0_1
private lemma hu_s22_0_1_6 :
    u_s22_0_1_6.Nodup ∧ (∀ x ∈ u_s22_0_1_6, x < 108) ∧
      ((true || Nat.ble (6 + 1) ((108 - 1 - 6) % 7)) = true ∨
        ∀ x ∈ u_s22_0_1_6, 108 - 1 - x ∈ u_s22_0_1_6) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_1 (Or.inl rfl)
private def cert_s22_0_1_6 : CoverCert :=
  .l 31 0xb535ad732307c6739da74ddb15e6a98e733ccd315c56b364e0d8c5ce4356b
private lemma ref_s22_0_1_6 : OddCoverRefuted ps_22_108_3 u_s22_0_1_6 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1_6
    (rfl : verifyCert 3 cert_s22_0_1_6 108 ps_22_108_3 u_s22_0_1_6
      19 true 0 [] = true)
private def cert_s22_0_1_sk : CoverCert :=
  .c 2
private lemma ref_s22_0_1_sk : OddCoverRefuted ps_22_108_3 u_s22_0_1 20 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_1
    (rfl : verifyCert 3 cert_s22_0_1_sk 108 ps_22_108_3 u_s22_0_1
      20 true 0 [] = true)
private lemma ref_s22_0_1 : OddCoverRefuted ps_22_108_2 u_s22_0_1 20 := by
  refine oddCoverRefuted_of_branch (L := 108) (symBroken := true)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s22_0_1.1 hu_s22_0_1.2.1 hu_s22_0_1.2.2 ?_ ref_s22_0_1_sk
  intro rn hrn
  rw [show activeRes 108 7 true u_s22_0_1 7 =
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1_2
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1_3
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1_4
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1_5
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1_6
  exact absurd hrn List.not_mem_nil
private def u_s22_0_2 : List ℕ := filterNotResU 5 2 u_s22_0
private lemma hu_s22_0_2 :
    u_s22_0_2.Nodup ∧ (∀ x ∈ u_s22_0_2, x < 108) ∧
      ((true || Nat.ble (2 + 1) ((108 - 1 - 2) % 5)) = true ∨
        ∀ x ∈ u_s22_0_2, 108 - 1 - x ∈ u_s22_0_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0 (Or.inl rfl)
private def u_s22_0_2_0 : List ℕ := filterNotResU 7 0 u_s22_0_2
private lemma hu_s22_0_2_0 :
    u_s22_0_2_0.Nodup ∧ (∀ x ∈ u_s22_0_2_0, x < 108) ∧
      ((true || Nat.ble (0 + 1) ((108 - 1 - 0) % 7)) = true ∨
        ∀ x ∈ u_s22_0_2_0, 108 - 1 - x ∈ u_s22_0_2_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_2 (Or.inl rfl)
private def cert_s22_0_2_0 : CoverCert :=
  .b 15 0x6290e6419273a1284a14a5a98962d665b56a5ad694a528524c8318e631c85 [.l 15
    0x7390e6421294a9293a92a5b16c5316d5296a4a52942107420e731886, .l 31
    0x739308a9d4a4eb27e279c6715c66dcd5a97dd6d49d6547b1d162de9, .l 15
    0x3986739cc7428e94292a7394b6a9af62dac4a5285a50b39cc749c65, .l 31
    0x16c4bd6e6c1b38ce71bc6d5bd2f86eb75a5ef58d2939521183e4d6c52c, .i, .l 31
    0x7adee8c652756719da95adb567ef56c5a1aade78846cd7d5eb6a98c, .b 15
    0x4300e5418ca4a9485a94b62d4c5358c5b586529495290841ce929ce5 [.i, .l 15
    0x438505414e9428cb4256a5316b6ad2b3a10a4a14a39ca749ce6, .i, .l 15
    0x6208e741ce9521274a92b5a56c6296c6252a4a528418e821ce6, .i, .i, .i, .l 15
    0x4290c741ce9421294a94c52d4d6316c1a94a5250741cc849ca7, .i, .i, .i, .i, .i] (.i), .l 31
    0x799ed73e367c9f1a5ab8be6f2cd33bc72b7c52767c26f8b9b06ad2d, .b 15
    0x2948739ce73a50942d4b5b96b6b8ce7b56c6352b42d4949ce739485 [.l 15
    0x39cc83a0e741caa52d2a5a94c52d6d531483a90a4190741884, .l 15
    0x29c883a106428e951d0c6a94c629cd4ad86421683a5062a083, .i, .l 31
    0x2d4c745d17465075ab6f5eb8f779a9eb3d95f35949cf6a54d, .i, .i, .i, .i, .i, .i, .i, .l 15
    0x298a731ce841d094a18a6256c5b188631484a5083a508414c4, .l 15
    0x31ce739ce649d275254b7218c62d6d4a5893a1473a0c639884] (.i), .b 15
    0x310a62a0c93292759d4b5216c5accc5a18b5a1293a92a31ce6220a5 [.l 31
    0x731d06c5cec41b97cfd5b5696b570fdcb0994e53abdae638aa, .l 15
    0x630d0539d07421085a54d5ad6b5b949528e8528e839ca731ce3, .l 31
    0xc6b5cc841b37ce13946efd56d9b5a79bba958c6d37c5cf4b9ed, .b 15
    0x1c86398eb329465194b531ab5b1296b14842169518e42a0a5 [.i, .i, .i, .i, .l 31
    0x290d5dd926bab0b56d3dee9ac5b95c3db6b5a0f92a4a, .i, .l 31
    0x711917c6cdaddb775b1afdeba8cb98839fc8b608444d0, .l 15
    0x6314e7528e8399475a52b6296a4ad68421c9498e9320c5, .b 15
    0x1ca6395673a50552d6b6b94c62dec629283acea420a6 [.l 15
    0x218e74254841d89525af62d69621883b0e5398c6, .i, .i, .b 15
    0x20c638da83250a62daa539cc7bdab42547520e5 [.l 15 0x7320e64a94862d6962d2a4312b4a1a739ca6,
    .l 15 0x7520e662528425686a5685256a49da749ce4, .i, .i, .l 15
    0x3a9275212a3a56e4b50d5a54a5a8ec31ce4, .i, .i, .b 15
    0x394a71b1094298b6a9ad63dcd5a12851d05 [.i, .l 15 0xca4218b4296a5b1aa6290b424e741905, .l
    31 0x14599f884214ade5fd6bdfd5a2fa3daa, .l 31 0x2159c672a4716b6b3add31c9d2517320a, .l 31
    0x293846158c6b6b76f8be674a3e537b5cb, .i, .i, .l 15 0x148524e94a10b5314b4b56c61948398c5]
    (.i), .l 15 0x849cc65254652d696a54c5294b421c63a4c5] (.i), .l 15
    0x39cc74a9084a10b5a96e5ad695b1493a547318e5, .i, .i, .l 15
    0x29cc652d274990b421c85298962907630c7320e5, .i, .i, .i, .i] (.i), .i, .b 15
    0x1c64395a652cc84256b52d4c3b58a4a0ec428e931c85 [.l 31
    0x326104ed75b2df4bdb989d61cc51ccbe22f8c92b, .i, .i, .i, .i, .l 15
    0x394e8498e84198b5a54b6294d5ace751d672a4c4, .i, .i, .b 15
    0x20662bce9419095294c4adac4a94861d88518c4 [.i, .b 15
    0x394e379d28320ea6312e69d694290c4b0e5 [.l 31 0x105b93fa520f95b70cfa3384aafa3acd, .i, .i,
    .l 15 0x7319a93a0e74a9e95b5095214752ce6, .i, .i, .i] (.i), .i, .l 31
    0x925cfecaf1b46bc9da37d4a92659d8635aa, .i, .i, .i, .i, .l 15
    0x819ce951d494b5685298a5a14869d2639903] (.i), .i, .i, .i, .i] (.i), .i, .i, .i, .i]
    (.i), .l 15 0x6408e6418c841d695ad0c4316d5314a5310849ce852086494e5, .l 15
    0x7290c73a0c861d495a92b4ad4d5b1ac4b4ab519074a0e649865, .l 31
    0xd781ce8c60fa3d969de99c62ba9d219b6a12946327c1af63c46, .l 15
    0x4314e62a10849d2a5294b625ac735ab5992a5a928398e649c66, .l 15
    0x64152641ce6520ec42d6c5a98a631686298649ce83a0e931c64, .l 15
    0x438ce731ca939d6752d8b5ad6b5a9ac5950b39d4a424e922086, .l 15
    0x2986442108419675a92b63d8c52d4962da4528e951d061a0a4, .l 15
    0x2a0a6320e551d0a5b90d3a5ab6b10c5350a598e861d2831ca4, .l 15
    0x739ce7420e841d496252c3a12c531675296751ce941cc731c84] (.i), .l 15
    0x43190549526425264a94b5a56b595cc52da95254c4a549498e642066] (.i)
private lemma ref_s22_0_2_0 : OddCoverRefuted ps_22_108_3 u_s22_0_2_0 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2_0
    (rfl : verifyCert 9 cert_s22_0_2_0 108 ps_22_108_3 u_s22_0_2_0
      19 true 0 [] = true)
private def u_s22_0_2_1 : List ℕ := filterNotResU 7 1 u_s22_0_2
private lemma hu_s22_0_2_1 :
    u_s22_0_2_1.Nodup ∧ (∀ x ∈ u_s22_0_2_1, x < 108) ∧
      ((true || Nat.ble (1 + 1) ((108 - 1 - 1) % 7)) = true ∨
        ∀ x ∈ u_s22_0_2_1, 108 - 1 - x ∈ u_s22_0_2_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_2 (Or.inl rfl)
private def cert_s22_0_2_1 : CoverCert :=
  .b 15 0x39488391263ad284998c4b18b631ef6ad8c5a5aa32d0a5a0c929d052a066 [.l 31
    0x4ae138ba2e8ce949c5f5be2d5b6b75c5e97bded4a464d8b2318358b, .b 15
    0x14a629109520e95296a5ad4d6b5cc6bd2a629294a547320e7320a8 [.i, .l 31
    0x3d5091650952b594a7acd25ac6736bc6b0a529183a104bd8a, .i, .l 31
    0x1daf5aa108cab48d2b6c5bf8ee317c5696ac2537ae4d731cd, .i, .l 31
    0x1e9741b08d654a4ed4e535ae6ef8fc6937ce507364e62e70, .i, .l 15
    0x10a7221693a10c4a14b4ad6c6b1894b1296290b2a107318c8, .i, .i, .i, .i, .i] (.i), .b 15
    0x1034208a29969321ac3a92a63dec52d676a5865ace45150812447 [.l 31
    0xf268e8db3dcbbde5e9e7fcd637d9761aa4a0bb3a513412f, .l 15
    0x248640d4932d284ad6a62cca7bd4c5a50b3a967420c71a085, .i, .l 15
    0x1c87394c94a927528eb5a56d7b14e5218b3a1874248a298a5, .i, .b 15
    0xa22524518ab4a58a42d8b7bd8b69d4862d65224aa41165 [.i, .l 15
    0x8829547331276354b4a9ee5acce5ad4a4150639145, .l 15
    0x24683954a3252b6a16b63dcc52d2d42d29418c738d06, .l 15
    0x92212551969535e85a54f7a1877a94b315264a48a, .l 31
    0x4d2f7a26e7de4f9f6d3c7715c3fb4bced0751afa226c, .b 15
    0xa229425158a42ce95a9ef5a9865ad8b2a88b49169 [.b 15
    0xa2292b235293a58a7bd8b6994d5992b49169 [.i, .l 15 0x20c9424ca53d0959dad5a4ed51d0841508,
    .i, .l 31 0x41f08be18aedd4adbb4c5a1db5ded839d3, .b 15 0xa5254562509629ef629a66acc95a56a
    [.l 15 0x292a5112552def5a9e573cab62949, .l 31 0x4a1355a10c63ffd6772b6551acab7, .l 15
    0x2509495cc425ac7bdcc3358651d69, .l 31 0x52d7dabf865ed1ffe7e56979c4eb0, .l 15
    0x290851d6752dcf7b96f3ace941d47] (.i), .l 15 0x1d0839d887212c4b92a5a1ec624e941d0a, .i,
    .i] (.i), .l 15 0x1ce741d085a12f4a9696a94c3b9495a0e841529, .i, .l 15
    0x1263a4a83292f3a52d6a52a3bd8959906420c9, .i, .l 31
    0x39b07ca368cf6fb5a59c569677274a3def62dcf, .i, .i, .i, .i, .l 31
    0x3d6f7ba568cbf0b4e7ba5acef4e5694df382a0f] (.i), .l 15
    0x24a9315683ad285b8ea5b1cd52de862947324c840d27, .l 31
    0x2a89c5744b2d497e367ffd4a621fddab85d57392289, .l 15
    0x244739907524c96a54a63dcc5b92e52d464a0c730d26, .l 31
    0x2286be2f84e319ea12b7f94ade3cac6d77c6ac5c4f1, .i, .i, .l 15
    0x2448321084a4eb719496bdeb5a5a9525663a4a640d06] (.i), .i, .l 31
    0x29354ce6ec45cfc429ab5bdcacf5796677ad6b16ae124c8ed, .l 15
    0x188838d263a90b5ad8b535cf62d6d4ad6942ce6510ea2a084, .l 15
    0x18462a0e74a4eb4a56b5bde93ad8a5a1494acea59507220a5, .l 31
    0x1c67c1f364ad2ad750de6fbdfed6ecf31a3e197508d91d6b, .i, .i] (.i), .b 15
    0x24a5320c6421285256b43d6c6b9ae6b58b6a56b3a94a41ce7194e7 [.i, .i, .i, .l 15
    0x18c839c893a5294294862dcc6b14b5258d528eb624a731505, .i, .l 15
    0x1252a105419684354a7ad8d731ad7a5864ad4b3a4e8310e6, .l 31
    0x31cc8b1d1742516caf8b63faf5b58ae236bd6918ca326320c, .i, .l 15
    0x20a8418e74a9484a14c6358c52d6d5252b5a928495292a0c5, .l 15
    0xe549cc7425094a12c72dad6354c72d896a9084a4c6394c6, .i, .i] (.i), .l 31
    0x362f8a9ed9c6d6b5636a6756cf718ce6f6752b6b524f8ba307b12e, .l 31
    0x31d38428f9da5495377c6f99a6b9cd5f349d25494a51641ef6ad8c, .l 31
    0x6a1d073dd084ed485a38bdf5ae5b37deef58e291bc2536426d639ae, .i, .i, .l 15
    0x31cc9399283a5075a54b7314b6358c7316a5a12a5210539d07214c5, .l 15
    0x298c83a50749d07521475b18e6318d72d6b5a94a4a94742508414c4] (.i)
private lemma ref_s22_0_2_1 : OddCoverRefuted ps_22_108_3 u_s22_0_2_1 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2_1
    (rfl : verifyCert 9 cert_s22_0_2_1 108 ps_22_108_3 u_s22_0_2_1
      19 true 0 [] = true)
private def u_s22_0_2_2 : List ℕ := filterNotResU 7 2 u_s22_0_2
private lemma hu_s22_0_2_2 :
    u_s22_0_2_2.Nodup ∧ (∀ x ∈ u_s22_0_2_2, x < 108) ∧
      ((true || Nat.ble (2 + 1) ((108 - 1 - 2) % 7)) = true ∨
        ∀ x ∈ u_s22_0_2_2, 108 - 1 - x ∈ u_s22_0_2_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_2 (Or.inl rfl)
private def cert_s22_0_2_2 : CoverCert :=
  .b 15 0x3294a4399083a4e84a56a5256b4318c5b16b5acca4a92842ce731cc7398a6 [.i, .l 15
    0x521ca52a1284252952d4a431aa6b16c52d4b52d4a5254739ce7318c6, .l 15
    0x418c6329074290852d6a635ab7318e7b14c3292a52528398a739484, .l 15
    0x429cc53a0e8529095ad2a6310c5318c5b96b3ad4b5a9064a4c739887, .l 15
    0x218e741ce742928425494b16c5318d5256a3a92a525274150541cc7, .l 15
    0x390a5425284a1085216c4b5a65b56a6b14d429885214651944394c7, .b 15
    0x214852a1093a5084b1694ad2c6356b631855214b428a829ca639ca6 [.l 15
    0x190c649cca4994a5294b62d6e6396b615885292839487298c6, .l 31
    0x2bd928528d6de0cbe313bdbd7d4f99bb2ef85dcf6424a92dcb, .l 31
    0xd6b1cd7b1b674673852b8a6294bd710aca958bdb26d1717360b, .l 15
    0x7294a642508520e94a56c4b12c6294c42cea425454a0c731907, .l 15
    0x29ca73a10549cea4a9094a98b52d6b530c9625294212239d25, .l 31
    0xb92d6e93d8da41769d6fcc5a988f295b3691b49f27b9c5835c9, .i, .b 15
    0x1065120e931ce8628e85b16d531af1a90c5a187320c641cc7 [.i, .l 15
    0x41ca642909431474298b5a92a5352a4a50b49d0541ce8, .l 31
    0x39677b66f6c5dc8b775c3f36dce14bee3a5c8ab8bdf1, .i, .b 15
    0x87228c63212b5a92a5b96d635875a8eb49907328e7 [.l 31
    0x2ce8b2db3a5672977ffaef997d314a462f7aa8e, .l 15
    0x31cea5a10a525685a94d5a9884a9095292829cc6, .i, .i, .i, .i, .l 31
    0x29caac5aea4257a5e9aa5f9396297ad9f273d92, .i, .l 15
    0x298aa499085a96a4adea4b1a94296952505298e5, .i, .l 15
    0x192551ce84b5aa52d27735ed52ce961548338e7, .l 31
    0x5350fa4a33ada76953b685375b3f74bc22c7b16c] (.i), .l 31
    0x735a95575073e4d9bf75bded1dc27393af2bbe2a53650, .l 31
    0x5218b5e62d8e6b38ead9edeb79da96b4f127556a7ba33, .l 15
    0x320c642547425285ad697312a5354a421285190429927, .l 15
    0x5390e94ad073a9684a14a5316969d274a5673a066320e5, .i, .i, .l 15
    0x63948742cc8329485298c5a94a6a1484212a398a63a0e6, .i] (.i), .l 31
    0x76318e6e18da4e14b4e75e62b97e613b37149c64f73dea7398b, .i, .l 15
    0x29ca64a0c8419285a54a6ad6a629aa330e95a4e8421043a0c6, .i, .l 15
    0x29cc84a0e54a10a4a50a72d893ad4c62d295a10739c883a0e5] (.i), .l 31
    0x51d6c7c1f174614a5315cee39d6b5fbeed6adaf6b55d1645b062dce, .l 15
    0x198c539d293a1085ad4c535ca5a18c6b58c3a94a4a92939525414c7, .l 15
    0x2314c7319483a5283a56b625a96a98e6316c32d6a52149320672a0a7, .i] (.i)
private lemma ref_s22_0_2_2 : OddCoverRefuted ps_22_108_3 u_s22_0_2_2 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2_2
    (rfl : verifyCert 7 cert_s22_0_2_2 108 ps_22_108_3 u_s22_0_2_2
      19 true 0 [] = true)
private def u_s22_0_2_3 : List ℕ := filterNotResU 7 3 u_s22_0_2
private lemma hu_s22_0_2_3 :
    u_s22_0_2_3.Nodup ∧ (∀ x ∈ u_s22_0_2_3, x < 108) ∧
      ((true || Nat.ble (3 + 1) ((108 - 1 - 3) % 7)) = true ∨
        ∀ x ∈ u_s22_0_2_3, 108 - 1 - x ∈ u_s22_0_2_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_2 (Or.inl rfl)
private def cert_s22_0_2_3 : CoverCert :=
  .b 15 0x521906320aa425096252c4a5ac731aa6b16c62d2a5256a49d27420c7314c2 [.i, .l 15
    0x1846319293a90a6254b3a1ad7392d62d6d6b1495a52949ce6318a7, .i, .i, .i, .i, .l 15
    0x43150731ce94212b4a1694b1ad6216c5ad6752d2a42147420c739905, .i, .l 15
    0x194a831505520e85a16a4b16d6292c5b56b42547528e842506294c5, .l 15
    0x4294e7320e951d4a321483b16a5ad6a4b1494ad0a424e831ce629cc8, .i] (.i)
private lemma ref_s22_0_2_3 : OddCoverRefuted ps_22_108_3 u_s22_0_2_3 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2_3
    (rfl : verifyCert 4 cert_s22_0_2_3 108 ps_22_108_3 u_s22_0_2_3
      19 true 0 [] = true)
private def u_s22_0_2_4 : List ℕ := filterNotResU 7 4 u_s22_0_2
private lemma hu_s22_0_2_4 :
    u_s22_0_2_4.Nodup ∧ (∀ x ∈ u_s22_0_2_4, x < 108) ∧
      ((true || Nat.ble (4 + 1) ((108 - 1 - 4) % 7)) = true ∨
        ∀ x ∈ u_s22_0_2_4, 108 - 1 - x ∈ u_s22_0_2_4) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_2 (Or.inl rfl)
private def cert_s22_0_2_4 : CoverCert :=
  .l 31 0xb5350d7ca4d84d92a56d4ccf5ccf3b99eb97bdb94a62529c9d1831ce6b94c
private lemma ref_s22_0_2_4 : OddCoverRefuted ps_22_108_3 u_s22_0_2_4 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2_4
    (rfl : verifyCert 3 cert_s22_0_2_4 108 ps_22_108_3 u_s22_0_2_4
      19 true 0 [] = true)
private def u_s22_0_2_5 : List ℕ := filterNotResU 7 5 u_s22_0_2
private lemma hu_s22_0_2_5 :
    u_s22_0_2_5.Nodup ∧ (∀ x ∈ u_s22_0_2_5, x < 108) ∧
      ((true || Nat.ble (5 + 1) ((108 - 1 - 5) % 7)) = true ∨
        ∀ x ∈ u_s22_0_2_5, 108 - 1 - x ∈ u_s22_0_2_5) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_2 (Or.inl rfl)
private def cert_s22_0_2_5 : CoverCert :=
  .l 31 0xb6adaf7c5f08ca76a5b16b631a86fbacf338cdad4a56129c9ec8398c6b168
private lemma ref_s22_0_2_5 : OddCoverRefuted ps_22_108_3 u_s22_0_2_5 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2_5
    (rfl : verifyCert 3 cert_s22_0_2_5 108 ps_22_108_3 u_s22_0_2_5
      19 true 0 [] = true)
private def u_s22_0_2_6 : List ℕ := filterNotResU 7 6 u_s22_0_2
private lemma hu_s22_0_2_6 :
    u_s22_0_2_6.Nodup ∧ (∀ x ∈ u_s22_0_2_6, x < 108) ∧
      ((true || Nat.ble (6 + 1) ((108 - 1 - 6) % 7)) = true ∨
        ∀ x ∈ u_s22_0_2_6, 108 - 1 - x ∈ u_s22_0_2_6) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0_2 (Or.inl rfl)
private def cert_s22_0_2_6 : CoverCert :=
  .b 15 0x7315073a4e85252a4294b62d6d5b1ad5b56c62d4b4a929520e7398a6294c2 [.i, .i, .l 31
    0x7ae0e64dce746317d277ae635d66b8bd6b5aca529396e7c58f92d2d, .l 15
    0x318c7318e73a12a4a98a5b16b5b5ac62d6c52d6a5a529420e431ca5, .l 15
    0x39d0841ce64292a4298b5316a6316d4b14a429494a0e83a0862a0c5, .l 31
    0xa3935736d27de73b4ab5de2be957dca5ed7b42147d69153e097a5e5, .l 31
    0xa7b9ae8c5efa4ab1962f4a56d8ce352b5a70bded58ca507360c5bdc9, .i, .i, .l 31
    0x1069e0d6462f84e14856969dab4ddf38bdb36bd293a4df1841ab6bd8e, .i] (.i)
private lemma ref_s22_0_2_6 : OddCoverRefuted ps_22_108_3 u_s22_0_2_6 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2_6
    (rfl : verifyCert 4 cert_s22_0_2_6 108 ps_22_108_3 u_s22_0_2_6
      19 true 0 [] = true)
private def cert_s22_0_2_sk : CoverCert :=
  .c 2
private lemma ref_s22_0_2_sk : OddCoverRefuted ps_22_108_3 u_s22_0_2 20 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_2
    (rfl : verifyCert 3 cert_s22_0_2_sk 108 ps_22_108_3 u_s22_0_2
      20 true 0 [] = true)
private lemma ref_s22_0_2 : OddCoverRefuted ps_22_108_2 u_s22_0_2 20 := by
  refine oddCoverRefuted_of_branch (L := 108) (symBroken := true)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s22_0_2.1 hu_s22_0_2.2.1 hu_s22_0_2.2.2 ?_ ref_s22_0_2_sk
  intro rn hrn
  rw [show activeRes 108 7 true u_s22_0_2 7 =
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2_2
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2_3
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2_4
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2_5
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2_6
  exact absurd hrn List.not_mem_nil
private def u_s22_0_3 : List ℕ := filterNotResU 5 3 u_s22_0
private lemma hu_s22_0_3 :
    u_s22_0_3.Nodup ∧ (∀ x ∈ u_s22_0_3, x < 108) ∧
      ((true || Nat.ble (3 + 1) ((108 - 1 - 3) % 5)) = true ∨
        ∀ x ∈ u_s22_0_3, 108 - 1 - x ∈ u_s22_0_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0 (Or.inl rfl)
private def cert_s22_0_3 : CoverCert :=
  .b 15 (Nat.add 0x98e8420e84a5284a52a5a96c5b18b5ad6b52d694a5294210841d0839cc739485 (Nat.mul
    0xa6298c63 (Nat.pow 65536 16))) [.b 15
    0x683110629cc64996a425484a96c529ac5a58a4352b528c9425273248831c85 [.l 15
    0xe631ce6418e83a5494a92a3a96a5a5694a1484a10931d29414e729c25, .l 15
    0x7418c53190a41d274a96a5b12a4adab3a1694290751d0b31d0741ce4, .i, .i, .l 15
    0x6418a841cc842d075254a4b1aa535ab6250b6292a3252b498c631c46, .l 15
    0x7419052a1063a50a4ad4b62d6a5b54a5ad6a524eb3a5494a4e532067, .l 15
    0xc6395073a0c939d085a5485a94a4ad695256b4a526421294a0e732047, .l 15
    0x7310e82a0e94a5295a90a5314a5b4cb4a9484a52832507324c729ca6, .b 15
    0x49489315272a9ab4a90a535aa4b56862da85a94549d492a8692a0a4 [.i, .l 31
    0x72d10635edbda768bab6e42f5dd6b6b5f526e991bba30839ca, .l 15
    0x294e5398e74a10a4a94b4a54d5ac8b5a10a4a8e841909390e6, .l 15
    0x398e839948529085a54b52d4a6a5673a8ec42508414e829c88, .l 15
    0x31888295085250a4996c5ad4a5a9ad5ad28519474a50631446, .i, .i, .l 31
    0xb5a6126b9ad7d276b45f3bdf57b5e5aace549bdb36ca0b6b54a, .l 31
    0x125224c6ba8fa46357d296c4a93cd27baca7292e32645f063c0c, .l 31
    0xb62dd26be53846359bef5c5ad9bcef6bc6937cdd56b64d6b50e, .i, .b 15
    0x28c35186a325eb51949739497258a73129224ab4918a2a4a3 [.i, .i, .i, .i, .l 15
    0x31d2741d285b9094b94d6296c62d0a49d0439cab39884, .i, .i, .i, .l 31
    0x4d699b690a6f347d65ed3333ddef3aae2dbc93b4c4a7, .i, .l 15
    0x28e4595474b54762dcf6a9c85bd6a4a4aa4114c2a0c4, .i, .l 31
    0x93d136263186a4d8e7b58ea5aceb136d5b792eb364925, .i, .i] (.i), .i] (.i), .l 31
    0xc63dac7b64f946b48de76b673adead9cc3189d67494250641d06bd6b, .l 31
    0x1ef6adce831f29c9d2aceb5ad335a62f8a4f14b4a718ba4e8b98f6bc8d] (.i), .b 15
    0x5218c43190739ceb4a10a6216c529ab6b5896ad8c525684a10941d063a0c6 [.i, .b 15
    0x31103395073218a3a5475ad8c5b1ec43d4c6a56859d4a421273a0c7 [.l 15
    0x10c3394c73ad28425696298e6a1c97352d59d4942d2749ce8, .i, .i, .i, .i, .l 15
    0x3192639907420e83a9aa5212b5b16b4294842508424e849ca5, .i, .l 31
    0x735b06b232552b26523cb5eb5c6a389cf32846108cdb17c4ce, .i, .i, .l 31
    0x7ad8f5be0ba42b18ca16b62b9b5aaf9e292b5a9273d717bd4a, .i, .i] (.i), .l 15
    0x214e819ca73a0e84214b3a96b5356c5296a52589424e93a0c73a0e7, .l 15
    0x298c8291084254a4a96c5b16b5b58d62d4a5a569520e939ce6398c4, .l 31
    0x5b58b93d718c18face11c5717bdeb9cd9d8ae2929c5f1839915be0c, .i, .i, .i, .l 31
    0x5a9c953a3183a348d2f8ae354d735cbceb6d5ad2aca507c22d7c12c, .i, .i] (.i), .l 31
    0xd5b5ac7ba308d273ac2b7be6dbb6b99e6b4fc5af4a5675a4a108c20e5b92a, .l 15
    0x86318e639ca941d29529495356a5b5ab531ac6ad2a529294150842106314c5, .l 15
    0x8629ce741d094a9095294a5a58c6a58d5354d6312a5252b42107498c631ca4, .b 15
    0x873990731d0741d48431496196c5adab631896292852d27420e641cc731885 [.b 15
    0x541cc9418e83a0ea4b14969d6e62d8d6312a49d6b49d072a4e829865 [.l 15
    0x441d064192839d0a4218662d4a5a5aa521495150939d08424a7, .i, .l 31
    0x5b1f07c5d17c210a5276d5eb7a4af7ed6137ce128a9ae9c18a, .i, .i, .i, .i, .l 31
    0x7420d8c991841ba9e72fc2b5bc6397d51f09da0e8366c81988, .i, .i, .i, .i, .i] (.i), .l 15
    0x6321064154649d494a16a5316c5a96d5198d4a548420c741d07414c4, .i, .i, .l 15
    0x4398e831cc74212952d2a3b16b6b16d6b16a4a54a3a50839ce731c66, .i, .i, .i, .l 31
    0xe6b24b7260d84a12bd30eb62b3dde9996252ad66e84a4c94d8d6b54e, .l 31
    0xe639ae82a2f7465594e917deb7bdb17c5f15a5a949462e53e0e7354c, .l 15
    0xe8398e64150749d2c5294a4a94a6a98c5a58a49d2841d26418e739865] (.i), .b 15
    0xc441104325074950b521674b12b6314b6b56a4ad695ace83a1473a4a749087 [.i, .i, .l 31
    0xe6b96c6c62d7ba309d2d28db17b5f39b4f16ac9f4ace0e8b9ec7b64b, .l 15
    0x73a0c529d074252932d486294c5ad6c62d4d4254849d08398c8398c7, .b 15
    0x38d0248d292a4875accd4b10b5a96f7a9485258c3994b3194442869 [.i, .i, .i, .i, .l 15
    0x318c6224e441d684a0eb5396a6b16b5a90a5292a3a10639c86, .i, .i, .i, .i, .l 31
    0x34cfa9e756490db6350b3f34bfff4b4a74dc2584b2c6954d2, .i, .i, .i] (.i), .l 31
    0xe5bd4f6bdf1542739ce34ace5bbdb39c5e769d674ad1b28c62873968, .i, .i, .l 31
    0xb63528849f0646139d616ae71bbe737a5b37ad2987c2106c98d8a96c, .i, .i] (.i)] (.i)
private lemma ref_s22_0_3 : OddCoverRefuted ps_22_108_2 u_s22_0_3 20 := by
  rw [ps_eq_22_108_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_3
    (rfl : verifyCert 7 cert_s22_0_3 108 ps_22_108_2 u_s22_0_3
      20 true 0 [] = true)
private def u_s22_0_4 : List ℕ := filterNotResU 5 4 u_s22_0
private lemma hu_s22_0_4 :
    u_s22_0_4.Nodup ∧ (∀ x ∈ u_s22_0_4, x < 108) ∧
      ((true || Nat.ble (4 + 1) ((108 - 1 - 4) % 5)) = true ∨
        ∀ x ∈ u_s22_0_4, 108 - 1 - x ∈ u_s22_0_4) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_0 (Or.inl rfl)
private def cert_s22_0_4 : CoverCert :=
  .b 15 (Nat.add 0x98e83a14841d284ad4952d6c631ad631ab5ad2a5a50a4210941d0731ca539485 (Nat.mul
    0xa429ca53 (Nat.pow 65536 16))) [.l 15
    0xa5314a8398e7521084ad295254c5b58c5b56b42d4a4a929524e93a10531cc7, .b 15
    0x6318e542108425265296b5356c731ae6a9ac5ad6e525894a52741cc831cc4 [.i, .i, .i, .i, .i, .i,
    .i, .l 31 0x72dcd631f094a2eaca949d6b4de34abdab7c5a76756738ca0c9320e, .i, .l 15
    0x29cc731d084a4ea5256b5a1ab6ad6b6314a431284212939d2631cc6, .i] (.i), .l 31
    0xa6398f63e2f9ce52c52dcb5ef9d579fde7b9b6e97bdaac9ce518c20a6b1ab, .l 15
    0xe5398a842127429495254a5a56b6ad8d731aa5292962509428e731905318a5, .b 15
    0xa6398a73a0e8421494250c5296c6318c4318b52d6b4a4e842107398c7310e5 [.i, .i, .l 15
    0x639ca73a0e9521493a94b6294c5a18c629485a58949ce939d2739866, .l 15
    0xc729847320e84a54a3312a5b14a5a5aa5a96c3a5294254739cc6414e6, .l 15
    0x72208739d0951d094a58b6b18a5318d72da95ad2751d0a39ca7310c4, .l 31
    0xb4b5ab7be108d2f28cad3be3bbbeb6ddf338a631193eb0849ca63949, .b 15
    0x4398e639d0649d483a8ed5a94c6b1476292b62d0942129510a739505 [.b 15
    0x29ce7420e851d493a8ce5a96c5ad694ad6b4250842ca731506 [.i, .l 15
    0x41ca43994751d0a3b1094b1c95a96852907529453a0c7, .i, .l 31
    0xf83d6b8b9b794e72ac2d3aeb35b4a72ac5f0c3d8d62dec, .l 15
    0x8298a84292841d083b9095294c4a90b4a10d52087420c7, .b 15
    0x1ce839ccb4194832deb5b1aa5b56c6390939da641d05 [.i, .l 15
    0x192841c8c4154863d8d5296e5b5ce4a0eb324e6, .i, .i, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x9b5ef7c294a49f6e55f9e6a15ada7a6c2ec5b5ce] (.i), .i, .l 31
    0x7c20d4c1788dab29c793a4716b3a59a3e2fac26b5b1cc, .i, .i, .i, .i, .i, .i] (.i), .i, .l 31
    0xe7b8ce73a2d95e3476291dc6f4c5f5ba4b2cac9ee6462e5c584, .l 31
    0x116400f74a1285a0ca4b35b5ad6c4672c4f0f841d18b9ed83582, .l 15
    0x10629ca7395083a0e8431295b12c5b169528a85210941cc639cc2, .i, .l 15
    0xe7320a939ce64990b2a96c4ad4c5292b52cc85a0c851d05390e5, .l 31
    0xc631a753df0ac5d65da51d5f75c5715a52db5ca8e7d1cc4a608, .l 15
    0x739d2441ce83a50852d8859d0c5b1674a168528c6428e731903, .i, .l 31
    0xd9b92e8b9ed8de0ec2eba9dab7b629895a146c64e8d20d7ad85, .i, .l 31
    0x1cf6b1ef545ed9becdb4237766d5cd275a5653945b6a3deb7a1a9] (.i), .l 15
    0x629ca82a4ca3a50b421896352b62cce7298b52d085290a4a08531ce2, .l 15
    0x739c8831d094292851d4a5296b6256b5a54a5a12849d073a0c8310e4, .i, .l 31
    0x953e077be2f94e6da3b3396f76ceaf9f5e96d4e8f9560f9b5ec7c5a7] (.i), .b 15
    0xc3410a8415263ad475196c42d8b5adce62d6d5a18b328e959cca31d0522066 [.l 31
    0x105458b73dac7ca708cf3387b18d7338af2d5dc6b55cab38b60d4358f, .l 15
    0x631d0941906421495292a52d6a631695b14a3a5494292749ce8414a7, .l 31
    0xa632147426f94e308d6d6bdb989df1abd7309ca707466f6c9f07256d, .i, .i, .i, .i, .l 31
    0xd6adf08418d941f19c670cd719c5e77dd696ad6318ce4f8c9f38b988, .l 15
    0x5214e949d28421295a4ea4b16a5b58a6314a4a9695210639929418c6, .l 15
    0x73188739909524ca521aa5356b6358b5b92a625074a4e6320e6320a9, .b 15
    0x389224a4aa29d6a2ad8d429495bdeb529686316552cc54952912847 [.i, .i, .b 15
    0xca12124494cb52d8c4294b7bd6a5218c5a9652a8a948926 [.i, .l 31
    0x1913c22aa3ad4c67cfc469ffb690e42966ae4a744f5, .i, .l 31
    0x2743ce88ab2f7a5df5ad7ffb5690bceb6654f39a272, .i, .l 31
    0x2a89c5744b2d497e367ffd4a621fddab85d57392289, .i, .i, .i, .i, .i, .i, .i] (.i), .i, .l
    31 0xe7b8f364e0ea3dd1aca97ad337a4ed68de73946556bdcf5416c, .l 15
    0x731c68399064250a429494ad6b62d4b4292842507498c8318c5, .l 15
    0x52986731cc74a50a4214b535a93a98a4a5084a8e949507220c6, .l 15
    0x390e441d09321295a1696ad6c639486a54939d0b3a4a6490c5, .i, .i, .l 31
    0x6b5126264eabded9567c9df98c56da956189d24c93df14b94d, .l 15
    0x532068419484292942129625087354a5a12a3a5473a0c619ca5, .l 15
    0x531ca9399273a1084a50b4a94c62d2a6292b4a507498c829ca7] (.i)] (.i), .b 15
    0xa721cc631ce8425074a56b5a96c59d8c62daa5a9884a1094212741ce539cc5 [.i, .i, .l 15
    0x241ce522129429484314c629ce32d8b4b1896a10a3a4ea328a821c85, .b 15
    0x6414e830d294a12942d8c4ad88531ac5296d3a8e851d06498e631ce4 [.l 15
    0x87398a63a1284a90652d2c6ad895ad4a5a1474a10839ce5394c7, .l 15
    0x23990649d083a5085a9485216b52d495a5463a9283a4e701cc7, .l 15
    0x52a4a8420e7429466a94e6b18a621a9531094ad2649cc721ce4, .i, .b 15
    0x39ca639568421085ad6952d6b62d2a699474a8ea39d0739ce5 [.i, .b 15
    0x190641d873210d6356d5a98c52deb32145430c73a107 [.i, .i, .i, .i, .i, .l 31
    0x741cf5dad0846f2a55f0dc25b94631a52ec7c1ef, .i, .i, .i, .l 15
    0x18e9330e8439ce5b9895356f62144434a73a127, .i, .l 15
    0x398e432ce76a54a6258e6a14d59d0a4a50839cc9] (.i), .l 15
    0x73212721d4d4210b4292b529693b4e939d0852cc8318c8, .l 15
    0x6394c629d8841d6a4a54b63969521484a50b3992429ce8, .i, .l 15
    0x415053252a39d4842d6a4b9694a1a749ce93acc8214a8, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x739ae4d2768c616bc9d6ae292a7652952f1cb2075c212] (.i), .i, .i, .l 15
    0x3314e73a907420ca4292b4b14a5a92c51d8642d2741d07198e6, .i, .l 15
    0x6419063a507329485a9475b10c4216862d483aca8418c449907, .l 15
    0x5390a63ad085248b5294a5356b72d89430ca3a1293a0a3418e5, .l 15
    0xc829cc9425283a8e65a9695a9695ad6b499273a4e73a104398e6, .i] (.i), .l 31
    0x85b9ab6ce2fac250c5e98cef4dd6adae5eb3b4a31b520e835eb7b12c, .l 15
    0x6314e729ce941d474b1496adcc5b14b631aa6250849d29420e71a085, .l 31
    0x1ad445eb7bdd69c692a3f37b5eba96276c5eb4cb6b5949f08b1e46a5cb, .l 31
    0xd3b58f8b5d57be74c52f0ad2f9cc2f8b5b34ad612ac65384def6c208, .i, .i, .l 31
    0x9649ec6b2af8d66f9d356adff9beb36d6e93c3a4e9ca4f7bde67c149] (.i)] (.i)
private lemma ref_s22_0_4 : OddCoverRefuted ps_22_108_2 u_s22_0_4 20 := by
  rw [ps_eq_22_108_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0_4
    (rfl : verifyCert 8 cert_s22_0_4 108 ps_22_108_2 u_s22_0_4
      20 true 0 [] = true)
private def cert_s22_0_sk : CoverCert :=
  .c 2
private lemma ref_s22_0_sk : OddCoverRefuted ps_22_108_2 u_s22_0 21 := by
  rw [ps_eq_22_108_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_0
    (rfl : verifyCert 3 cert_s22_0_sk 108 ps_22_108_2 u_s22_0
      21 true 0 [] = true)
private lemma ref_s22_0 : OddCoverRefuted ps_22_108_1 u_s22_0 21 := by
  refine oddCoverRefuted_of_branch (L := 108) (symBroken := true)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s22_0.1 hu_s22_0.2.1 hu_s22_0.2.2 ?_ ref_s22_0_sk
  intro rn hrn
  rw [show activeRes 108 5 true u_s22_0 5 =
    [(0, true), (1, true), (2, true), (3, true), (4, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_2
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_3
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0_4
  exact absurd hrn List.not_mem_nil
private def u_s22_1 : List ℕ := filterNotResU 3 1 u_s22
private lemma hu_s22_1 :
    u_s22_1.Nodup ∧ (∀ x ∈ u_s22_1, x < 108) ∧
      ((false || Nat.ble (1 + 1) ((108 - 1 - 1) % 3)) = true ∨
        ∀ x ∈ u_s22_1, 108 - 1 - x ∈ u_s22_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22 (Or.inr (Nat.ble_eq.mp rfl))
private def u_s22_1_0 : List ℕ := filterNotResU 5 0 u_s22_1
private lemma hu_s22_1_0 :
    u_s22_1_0.Nodup ∧ (∀ x ∈ u_s22_1_0, x < 108) ∧
      ((false || Nat.ble (0 + 1) ((108 - 1 - 0) % 5)) = true ∨
        ∀ x ∈ u_s22_1_0, 108 - 1 - x ∈ u_s22_1_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1 (Or.inr (Nat.ble_eq.mp rfl))
private def u_s22_1_0_0 : List ℕ := filterNotResU 7 0 u_s22_1_0
private lemma hu_s22_1_0_0 :
    u_s22_1_0_0.Nodup ∧ (∀ x ∈ u_s22_1_0_0, x < 108) ∧
      ((true || Nat.ble (0 + 1) ((108 - 1 - 0) % 7)) = true ∨
        ∀ x ∈ u_s22_1_0_0, 108 - 1 - x ∈ u_s22_1_0_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_0 (Or.inl rfl)
private def cert_s22_1_0_0 : CoverCert :=
  .b 15 0x7198c5298e8424e63a54c5294d6298c6a9aa5a9a75a52a4a12639ce4318c5 [.l 31
    0x5b9ac5b2717d26e94f57adbf9ceb57df6b4d326eb4e327b9c97b98a, .l 15
    0x7214e721d284252952d895318c62d4b5a9aa59d49525272a10631ca3, .l 15
    0x390c729ca7421494a12b5258b5a9ab6254b59d495290831cc721d06, .l 15
    0x420a52212a4254842d2c629ce3ad8b4b1896a12a3a4ea328a929ca6, .b 15
    0x410a6291094a1274adaa4258a5b5ac4318d3290a59d4649905318e4 [.i, .l 15
    0x8394a531d284a9054ad2c62d8962d4a5a54849d0831ce5414c7, .l 15
    0x414e541d073a8e85a5685298a5ad6b5a546429083a0e809cc7, .l 15
    0x2a4a6424e63a5066294d6b98a6a1a9530ea3ad0541ca811cc5, .i, .b 15
    0x2084311284a0c8535494316c6b18b7156852ceb4192639ce5 [.l 15
    0x1ce52210a41909720ed5352c5b90852d876912229ce7, .i, .b 15
    0x1053996939d0c6b56c629cc6b1cc4254652ca839cc6 [.i, .i, .i, .i, .i, .i, .i, .i, .i, .l 15
    0x18e9330e8439ce5b9895356f62144434a73a127, .i, .l 31
    0x4188661ccc5af6bd73cfcf7dcca779cdf283d72] (.i), .l 15
    0x41ce72196c41d0a3ad2c5316a438e849d084ad08294c9, .l 31
    0x8290c6b2f17477494755e7b56bbeb3bddf88326a535af, .i, .l 15
    0x415053252a39d4842d6a4b9694a1a749ce93acc8214a8, .i, .i, .i, .i, .i, .i, .i] (.i), .l 15
    0x8218e731d873a927529295b94a62188424ca424c7318e7398e6, .i, .l 15
    0x314c73a50749ca94a92a5316b5ad4d5198742d2741d0721ce6, .i, .l 15
    0x419073a0e7425084a5064b54a49d486252942ce7418e341ce7, .l 15
    0x410a6328c7520ab5a94a6356b731a94accb42129320c3398e5, .l 31
    0x124bd8f74e4d7d9edc56b4a5355b5336a368f949b06c22b929c9] (.i), .l 31
    0x5b14a6466fa422fc5a78bf395cef3afd715aca93b4e4d7b5ea7b12d, .l 31
    0x695cf535d3936ae8e313ddf9cce678be776cca748c26f8b5b02c12b, .l 15
    0x819ce531cea4a5294a16c5ad6e5b14a7316a6196a4a4e849503314e6, .l 15
    0x194e7498e929d29529685256d625ab5a98b52d095a14a3a4e729d25, .i, .l 15
    0xe62a0a53a1284a109529294b1896ad4b52d2b4250a4a12639ce6318e6] (.i)
private lemma ref_s22_1_0_0 : OddCoverRefuted ps_22_108_3 u_s22_1_0_0 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0_0
    (rfl : verifyCert 7 cert_s22_1_0_0 108 ps_22_108_3 u_s22_1_0_0
      19 true 0 [] = true)
private def u_s22_1_0_1 : List ℕ := filterNotResU 7 1 u_s22_1_0
private lemma hu_s22_1_0_1 :
    u_s22_1_0_1.Nodup ∧ (∀ x ∈ u_s22_1_0_1, x < 108) ∧
      ((true || Nat.ble (1 + 1) ((108 - 1 - 1) % 7)) = true ∨
        ∀ x ∈ u_s22_1_0_1, 108 - 1 - x ∈ u_s22_1_0_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_0 (Or.inl rfl)
private def cert_s22_1_0_1 : CoverCert :=
  .l 15 0x6294c83190751d28531295252e6b98e6358b5316a4ad2a4a4e9420e6318a8
private lemma ref_s22_1_0_1 : OddCoverRefuted ps_22_108_3 u_s22_1_0_1 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0_1
    (rfl : verifyCert 3 cert_s22_1_0_1 108 ps_22_108_3 u_s22_1_0_1
      19 true 0 [] = true)
private def u_s22_1_0_2 : List ℕ := filterNotResU 7 2 u_s22_1_0
private lemma hu_s22_1_0_2 :
    u_s22_1_0_2.Nodup ∧ (∀ x ∈ u_s22_1_0_2, x < 108) ∧
      ((true || Nat.ble (2 + 1) ((108 - 1 - 2) % 7)) = true ∨
        ∀ x ∈ u_s22_1_0_2, 108 - 1 - x ∈ u_s22_1_0_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_0 (Or.inl rfl)
private def cert_s22_1_0_2 : CoverCert :=
  .b 15 0x294c439d08421255296b5316c731cf6a1ad62d6e529894a5474a0c831ce4 [.i, .i, .i, .i, .i,
    .i, .i, .i, .l 15 0x18a6294e8421274a96b4298c6ada56b54d62d4a4ad294a50641ce6, .i, .i] (.i)
private lemma ref_s22_1_0_2 : OddCoverRefuted ps_22_108_3 u_s22_1_0_2 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0_2
    (rfl : verifyCert 4 cert_s22_1_0_2 108 ps_22_108_3 u_s22_1_0_2
      19 true 0 [] = true)
private def u_s22_1_0_3 : List ℕ := filterNotResU 7 3 u_s22_1_0
private lemma hu_s22_1_0_3 :
    u_s22_1_0_3.Nodup ∧ (∀ x ∈ u_s22_1_0_3, x < 108) ∧
      ((true || Nat.ble (3 + 1) ((108 - 1 - 3) % 7)) = true ∨
        ∀ x ∈ u_s22_1_0_3, 108 - 1 - x ∈ u_s22_1_0_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_0 (Or.inl rfl)
private def cert_s22_1_0_3 : CoverCert :=
  .l 15 0x531cc731d074a5095a94d5296b629ae6b1ac5b12a529464a50842104318c5
private lemma ref_s22_1_0_3 : OddCoverRefuted ps_22_108_3 u_s22_1_0_3 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0_3
    (rfl : verifyCert 3 cert_s22_1_0_3 108 ps_22_108_3 u_s22_1_0_3
      19 true 0 [] = true)
private def u_s22_1_0_4 : List ℕ := filterNotResU 7 4 u_s22_1_0
private lemma hu_s22_1_0_4 :
    u_s22_1_0_4.Nodup ∧ (∀ x ∈ u_s22_1_0_4, x < 108) ∧
      ((true || Nat.ble (4 + 1) ((108 - 1 - 4) % 7)) = true ∨
        ∀ x ∈ u_s22_1_0_4, 108 - 1 - x ∈ u_s22_1_0_4) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_0 (Or.inl rfl)
private def cert_s22_1_0_4 : CoverCert :=
  .b 15 0x639c883a1484292a5294c5ad6c7358d6b1ac5256a5a5494a907398e531ca5 [.l 31
    0x645b27b2307ca149cad3c5f71c7375bda179d9b294dcc7420a6c569, .l 15
    0x398e739d084a10a5a98c52d6d6398d6b1476294a4a90841cc6218e4, .i, .l 15
    0x3a50549cc9521695296a62d6a6a96c5ad69529084a128414e631887, .l 31
    0xc5bdcd846509d2769c71785ab8d631b9ca95856f3a460f835ce5b58d, .i, .i, .l 31
    0xf838d26b6517ce91b3eb4bd6d4be2f7b56f7a5274942508c1ec5b5cb, .i, .i, .i] (.i)
private lemma ref_s22_1_0_4 : OddCoverRefuted ps_22_108_3 u_s22_1_0_4 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0_4
    (rfl : verifyCert 4 cert_s22_1_0_4 108 ps_22_108_3 u_s22_1_0_4
      19 true 0 [] = true)
private def u_s22_1_0_5 : List ℕ := filterNotResU 7 5 u_s22_1_0
private lemma hu_s22_1_0_5 :
    u_s22_1_0_5.Nodup ∧ (∀ x ∈ u_s22_1_0_5, x < 108) ∧
      ((true || Nat.ble (5 + 1) ((108 - 1 - 5) % 7)) = true ∨
        ∀ x ∈ u_s22_1_0_5, 108 - 1 - x ∈ u_s22_1_0_5) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_0 (Or.inl rfl)
private def cert_s22_1_0_5 : CoverCert :=
  .b 15 0x63188631ce93a1284292b5ad6c5b1ac4358a5318c525094a526398c7318e4 [.l 15
    0x29cc339d06425674a18a535cb6b58d7ad4c6a5484a50849ce63a0c2, .i, .i, .l 31
    0x7bd6e845f29ba7375af7c5af8c4736bd2b1c53139c1f16ba4f6352c, .l 31
    0xe5b0af5c2108ca76862f5b6ad8ccf92be718652748ce8e7b98e825cb, .l 31
    0x440ce7c212a3a3295715ddf57aeedbedf93be28faba356c16e73588, .l 31
    0x5b96b739d085271956f7b5fbbc77abe6b75ce6f1a4a94849cc6b949, .b 15
    0x39ca63990649d683acec6294c6b5865ad0d6310949d49514c7310e5 [.l 31
    0x10639ed4be2f9c28ea5619762f6cd275c5df39bdd6a39ce72d4d, .b 15
    0x1ce641cc752149328ed6256d62d494316b42109428a8294e6 [.i, .i, .l 15
    0x1ca43994651cca42d4a4b1ea5b16c52d0752967420a8, .i, .l 31
    0x7c08d835f595aacbc355b7f78bce5ac3defdc5d151dea, .l 15
    0x318a73ad28398e93b52862d8b4ad4c5212e51ca849907, .b 15
    0x1ce839ccb4194832deb5b1aa5b56c6390939da641d05 [.i, .l 15
    0x192841c8c4154863d8d5296e5b5ce4a0eb324e6, .i, .i, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x9b5ef7c294a49f6e55f9e6a15ada7a6c2ec5b5ce] (.i), .i, .b 15
    0x24e531cae43147525ad529ab5198e5a1275a165398e5 [.i, .i, .i, .i, .i, .i, .l 15
    0x2106319e85a0eb539696ad4c6290a3a90c324e6, .i, .i, .i, .i, .i, .l 15
    0x494c7395885a4e962d2c6a92852d673a94731906] (.i), .i, .i, .i, .i, .i] (.i), .i, .l 15
    0x41c66319064ad0a4ad496218a6adad629a6424e73a5072a8c4, .l 31
    0x116400f74a1285a0ca4b35b5ad6c4672c4f0f841d18b9ed83582, .l 31
    0xb5b56b7ae11849959e2d5b5e7aceb18bdd91b4e548b58d741c7, .l 15
    0x62a4c9320e8428e85a1496a94e52d4b42d4b2a8e749ce839901, .l 15
    0x8220a741ce75a0ea3a96c4ad4a5314c5b0a751ce951d0641504, .l 15
    0x390a32a108420cb3ad49631ec5a94b4b16e2a5484ace7310e4, .l 15
    0x418e43190732ce862dc861d2d5b5685a9884aca742ce7394e4, .l 15
    0x6418c629ce75210b431086250b5ad6a42d4b42508420c631ce3, .l 31
    0x8b54e8b230961ccdc29db62b8c66987ea555466f95e0d731a4, .i] (.i), .l 31
    0x3b9525517474df674314bde75e599de533ba6232bd6559c16c5c622, .i, .l 15
    0x6398a8418e8521493ad4c5ad8a5314c6290c5a92a4a529394e7294e5] (.i)
private lemma ref_s22_1_0_5 : OddCoverRefuted ps_22_108_3 u_s22_1_0_5 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0_5
    (rfl : verifyCert 7 cert_s22_1_0_5 108 ps_22_108_3 u_s22_1_0_5
      19 true 0 [] = true)
private def u_s22_1_0_6 : List ℕ := filterNotResU 7 6 u_s22_1_0
private lemma hu_s22_1_0_6 :
    u_s22_1_0_6.Nodup ∧ (∀ x ∈ u_s22_1_0_6, x < 108) ∧
      ((true || Nat.ble (6 + 1) ((108 - 1 - 6) % 7)) = true ∨
        ∀ x ∈ u_s22_1_0_6, 108 - 1 - x ∈ u_s22_1_0_6) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_0 (Or.inl rfl)
private def cert_s22_1_0_6 : CoverCert :=
  .b 15 0x439489391463ad274998b4a96b5b1ee6318d5a18932cea5a0a931d062a066 [.b 15
    0x9234a08a3156a2a1ab4254b5bdec5ad486298652ce4495281a446 [.l 31
    0x639525a24e74db09c678adaf9cde97b56369ca508b1d16358e, .l 15
    0x29ca7398c84a1275290a5216d6b16c5256a421483a0a9218c6, .l 15
    0x31868324a7421075210c4a96d5a58c425294a5283a0c8490e6, .b 15
    0x91a944518ab5258942d8b7bd8b69d685ad66224ab49145 [.l 15
    0x8829547331276354b4a9ee5acce5ad4a4150639145, .l 15
    0x24874154b3a54b6a16b5bdcc5312e3a92a398c739126, .l 15
    0x81a52551969535e85a52f7a1687a94b315054a48a, .l 15
    0x2488391473ad285396a6bd8b61dea62967328c749126, .b 15
    0xa229425158a428e95a9ef5a98652dab324ab49168 [.i, .l 31
    0x24c845517d27f7569ce4e538ff54ac22c7bdb0, .i, .l 15
    0x18e73a10b325e852d4b6294b4392b49ce7410e8, .i, .i, .l 15
    0x208739d274a16f425496ad2a33929420a939509, .i, .l 15
    0x1ca741cea429c85254d529887a54b4a10839508, .b 15 0xa2294b2b54a4256a7bd8b69d4d5994b4916a
    [.i, .i, .i, .l 31 0x41f0842189f211a4f94c5a3eb5ded8c5d3, .b 15
    0xa525656a4e9629ef629a66acca5a56a [.l 31 0x4a1355a10c63ffd6772b6551acab7, .l 15
    0x2509495cc425ac7bdcc3358651d69, .l 31 0x52d7dabf865ed1ffe7e56979c4eb0, .l 15
    0x290851d6752dcf7b96f3ace941d47, .l 15 0x292a5112552def5a9e573cab62949] (.i), .l 15
    0x1ce831d897212c4b92a59dcb624e941ce9, .i, .i] (.i), .l 15
    0x20a841d086212f425696296c339294a50839508] (.i), .l 15
    0x28a9395683b1095b4ea531ad4ade962548324c740d27, .l 31
    0x2a89c5744b2d497e367ffd4a621fddab85d57392289, .l 15
    0x248739907524e96a54a5bdeb5310e52d47420c838d05, .l 15
    0x104399063a529535095bdaa5350e5214c3a54532068, .i, .l 15
    0x2088391282b1065354a5b9ad528ee4ad4941d0640d28, .l 15
    0x2488320e84a8ea6a1496b5cc525aa525863a48741106, .i] (.i), .i, .l 15
    0x394a92a52759ce75a14b525ac5258a4ad0b5252a319082a086, .l 31
    0x5b16f6a26d7ce53b4b15a6798bdb178529384a4e8a9b363989, .l 15
    0x3146729ce7420ea4256b535a942d8a519294a50949507220c6, .l 31
    0x29c883dd25ca73a5334d5f1cd7716e52f0942147cced8a18a, .i, .i, .l 31
    0x351269a6daae0aada7ba5fd9d5b9b8e9f99ca6b9423043d2c, .l 15
    0x29c8739149329083a94b629096b54b524eb429283a0c719ca4] (.i), .b 15
    0x2a4c431cc73a5074a96b33d6d6b5ce6b98b7214c3292941d07198c7 [.i, .l 15
    0x398e839ca93a149425485adab5ad4a5a50c525085a0a821106, .i, .l 15
    0x1252a105419684354a7ad8d731ad7a5864ad4b3a4e8310e6, .l 15
    0x414a6394e839d2a3a16a4a98a7298b52cea529274a0e831506, .i, .i, .i, .i, .i, .i, .i] (.i),
    .l 15 0x318e8411074252952d2a5ad8c6b18b631293212b5292741d28398a6, .l 15
    0x399093a1474a5084296a5adab5318d6ad885212a421082a108414a6, .l 15
    0x62910739ce74254b4a52a62dac6b18b6b16842d4749d283a128298e6, .i, .i, .l 15
    0x8318a9395093a8c7628eb6ad6b5b54c6b52951d4b49d054210821886, .l 31
    0x5b5916ca0d939cf9c2d0be31dce71ae66b4bce949ce4d8ca108b188, .l 15
    0x62150841d073a529524ca4b1695b18b6314a4a969521263990949cc6, .l 31
    0x6a94d6aa34a45b2b5b189e2bce73b9dfdd4bce329c66d6bdad64151] (.i)
private lemma ref_s22_1_0_6 : OddCoverRefuted ps_22_108_3 u_s22_1_0_6 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0_6
    (rfl : verifyCert 9 cert_s22_1_0_6 108 ps_22_108_3 u_s22_1_0_6
      19 true 0 [] = true)
private def cert_s22_1_0_sk : CoverCert :=
  .l 15 (Nat.add 0x18e83994651d294ad494a16c531ad5b16c5296a5a54b4290849d083a0c531ca3 (Nat.mul
    0x529ca54 (Nat.pow 65536 16)))
private lemma ref_s22_1_0_sk : OddCoverRefuted ps_22_108_3 u_s22_1_0 20 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_0
    (rfl : verifyCert 3 cert_s22_1_0_sk 108 ps_22_108_3 u_s22_1_0
      20 true 0 [] = true)
private lemma ref_s22_1_0 : OddCoverRefuted ps_22_108_2 u_s22_1_0 20 := by
  refine oddCoverRefuted_of_branch (L := 108) (symBroken := true)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s22_1_0.1 hu_s22_1_0.2.1 hu_s22_1_0.2.2 ?_ ref_s22_1_0_sk
  intro rn hrn
  rw [show activeRes 108 7 true u_s22_1_0 7 =
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0_2
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0_3
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0_4
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0_5
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0_6
  exact absurd hrn List.not_mem_nil
private def u_s22_1_1 : List ℕ := filterNotResU 5 1 u_s22_1
private lemma hu_s22_1_1 :
    u_s22_1_1.Nodup ∧ (∀ x ∈ u_s22_1_1, x < 108) ∧
      ((false || Nat.ble (1 + 1) ((108 - 1 - 1) % 5)) = true ∨
        ∀ x ∈ u_s22_1_1, 108 - 1 - x ∈ u_s22_1_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s22_1_1 : CoverCert :=
  .b 15 (Nat.add 0x1d0639ce8429294212a5a94b5adad5b16a5a94a421295210741cc731ce629ca4 (Nat.mul
    0x85394c73 (Nat.pow 65536 16))) [.l 31
    0xa7314f549d17caf18de91d6f96de359a77598def4bd66f9c6317bdcd7a989, .l 31
    0x16a631cf5be0c8ce549d696bdf99a637cd4f5bc6275a5291a45707320e5b949, .b 15
    0xc539cc839d293a8eb4256c430ec6356d5b18b431494296839d0831cc6390a3 [.i, .i, .b 15
    0x6298c639cc7425275296b5218b6b9ab6b16b5a94a49d09420a5398c4 [.i, .l 15
    0x21cc831ce74292752d6852d2a5a94b52969428e73a0e631cc4, .i, .i, .i, .i, .i, .l 15
    0x731ce631ca83a50b4a9295a56c7256b4a9e742ce8398c5418c5, .l 31
    0xc7bd8c835d1a49949cacebdad8c4ef1b5a92952716460f73d45, .i, .i, .l 15
    0x721cc631ce741d084a1475298b52d8b5a929518e84a0e7418e3, .i] (.i), .i, .i, .i, .l 15
    0x639cc929cc9321084b14b3296d5b16b5a9894294831d293212631cc4, .l 31
    0xa6b5ed841b274654a52d0a3f1ad6317be2d8aced39ca306ad6e7b98c, .l 15
    0x73a0e829ce93a4ea62d695a16c5b56b6292c52129420c831ca8394a2, .b 15
    0x7321074a10a49d485a1ac438ec7316c62d675250a620c7418e5410c3 [.l 31
    0x62dd38c26f9c65384e8eb5f17b4e95aea939464e8c54e6cd6b, .i, .i, .i, .i, .l 15
    0x418e83a147424e96a58d3b0ed6314c52d474a167398c82a065, .i, .i, .l 15
    0x62a0e8318e8421295a9456ad6d5316c4ad095212731ca8294e3, .i, .i, .l 31
    0xe5c5af6c9f18ca12b5258762f5ad23aa55d5a494e839f07ba06, .i] (.i), .i] (.i), .b 15
    0x8729c8929929328a85ad0b3a9895b58a5b5aa5256b42966498ea299443a084 [.l 31
    0x3739eb7c65164a508d299ac758cdb5abe2d7b5a7194e506bdad5bdd0, .l 31
    0x77360d4a9b16c673ac2f6866b9e5f57e5ed3e56b7a4df3935cc8b96c, .b 15
    0x29c881a4a9515453ad6862d885b14b7b14a42d0c624c9514ca22124 [.i, .i, .l 15
    0x29cc6311293250c42cc7625ab5b56b5ad884a968518e931d05, .l 15
    0x398e641907329095a5893294d5a92c5a90a425273a4c739484, .i, .i, .i, .b 15
    0x14e442c885152442d8c4b10d4b1ee4ad0953948590cb1a143 [.i, .i, .l 15
    0x21908324c44990c4a94d4b16e535493bd88524e749ce3, .i, .i, .i, .i, .i, .l 31
    0x5c9729ae756d1b6b5f3c96675fda4e87a149a59354a46, .i, .b 15
    0x150362c89595485b58d4394c7b94b325a93b08b12144 [.i, .i, .i, .i, .i, .i, .i, .i, .i, .i,
    .i] (.i), .i, .l 31 0x1609b2e546c18fae6bd8ddfcf4ef1aff55a59f35be83, .i, .i] (.i), .l 31
    0x6629cf63e0e9be7685658a4b55ae276946d17d2517c60c8b1c5, .l 15
    0x4294e7319675252c4294b4adca6b56a3a9674a52742126298a4, .i, .l 31
    0xa731ae82e2a8ca17a4af2b62f6e5e8d95eb3bc5ee9b2724b9a6, .i] (.i), .l 31
    0xc82a2c639d292df0a4a349d2aedded7d56d2bda959ce6d942315b5a9, .l 31
    0xce53e0f94a318b292952f6ad678adaf5aca93b461164e0f7ba0b835c9, .l 31
    0x77b54e9c655a3694a5296bde96fdaf8beaf5bd2919b58da2db16c9c7, .l 15
    0x3318e52a14941d294a9695316d72dad6294c528e95a0e8321063a0c6, .i, .i, .l 15
    0x86320e739d493a9275252b39d4c5a96a62d495212942529318c73a0c3, .l 15
    0x47318c64212932128425284a96b62d6a3a5695254941ce841d273a504] (.i)] (.i)
private lemma ref_s22_1_1 : OddCoverRefuted ps_22_108_2 u_s22_1_1 20 := by
  rw [ps_eq_22_108_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_1
    (rfl : verifyCert 8 cert_s22_1_1 108 ps_22_108_2 u_s22_1_1
      20 false 0 [] = true)
private def u_s22_1_3 : List ℕ := filterNotResU 5 3 u_s22_1
private lemma hu_s22_1_3 :
    u_s22_1_3.Nodup ∧ (∀ x ∈ u_s22_1_3, x < 108) ∧
      ((false || Nat.ble (3 + 1) ((108 - 1 - 3) % 5)) = true ∨
        ∀ x ∈ u_s22_1_3, 108 - 1 - x ∈ u_s22_1_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1 (Or.inr (Nat.ble_eq.mp rfl))
private def u_s22_1_3_0 : List ℕ := filterNotResU 7 0 u_s22_1_3
private lemma hu_s22_1_3_0 :
    u_s22_1_3_0.Nodup ∧ (∀ x ∈ u_s22_1_3_0, x < 108) ∧
      ((true || Nat.ble (0 + 1) ((108 - 1 - 0) % 7)) = true ∨
        ∀ x ∈ u_s22_1_3_0, 108 - 1 - x ∈ u_s22_1_3_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_3 (Or.inl rfl)
private def cert_s22_1_3_0 : CoverCert :=
  .b 15 0x7315073a4e85252a4294b62d6d5b1ad5b56c62d4b4a929520e7398a6294c2 [.i, .i, .i, .l 31
    0x82e2e64def6c25085677b61f4d6a99bd313ac2528b5708bdad8ad4d, .l 15
    0x318c7318e73a12a4a98a5b16b5b5ac62d6c52d6a5a529420e431ca5, .l 15
    0x39d0841ce64292a4298b5316a6316d4b14a429494a0e83a0862a0c5, .l 31
    0xa3935736d27de73b4ab5de2be957dca5ed7b42147d69153e097a5e5, .l 31
    0xa7b9ae8c5efa4ab1962f4a56d8ce352b5a70bded58ca507360c5bdc9, .i, .i, .l 31
    0x1069e0d6462f84e14856969dab4ddf38bdb36bd293a4df1841ab6bd8e] (.i)
private lemma ref_s22_1_3_0 : OddCoverRefuted ps_22_108_3 u_s22_1_3_0 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3_0
    (rfl : verifyCert 4 cert_s22_1_3_0 108 ps_22_108_3 u_s22_1_3_0
      19 true 0 [] = true)
private def u_s22_1_3_1 : List ℕ := filterNotResU 7 1 u_s22_1_3
private lemma hu_s22_1_3_1 :
    u_s22_1_3_1.Nodup ∧ (∀ x ∈ u_s22_1_3_1, x < 108) ∧
      ((true || Nat.ble (1 + 1) ((108 - 1 - 1) % 7)) = true ∨
        ∀ x ∈ u_s22_1_3_1, 108 - 1 - x ∈ u_s22_1_3_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_3 (Or.inl rfl)
private def cert_s22_1_3_1 : CoverCert :=
  .b 15 0xc6220c9324c84a50a3a92c5352b628ec7294b629084a92949ce631cc6410a7 [.l 15
    0x43190549526425264a94b5a56b595cc52da95254c4a549498e642066, .i, .l 31
    0xe6260f63a719ce0eb46f5b5e7abd358a4eb8b4e74ac64d5b5ee73d8e, .l 15
    0x7388e73a0c8521085254d5a54a531cb531874a52a42147418e9410c7, .i, .i, .l 31
    0xf539b3745efb52139cab5be6afb6af8b4b17b4ab1955f19bd8e5b12f, .l 15
    0x860a0a8319294a4eb4a56c5a9496296a628c94a9295a10831d07418a9, .l 31
    0xe33d8f7ba2f936339d2d5b5a73b6337c4ab4a424f8c64f6b9cc62d8d, .b 15
    0x528d0749ce54a1285258a7ad2d621af6316b5a14a5a92931906390a6 [.i, .i, .i, .i, .l 31
    0x625717c9ee8c6119cebcbcad6deed0c5f0fcd6d39ba0e725ef, .i, .i, .i, .i, .i, .i, .i, .l 15
    0x53190639cc8421083ad6a4298a5ad0b5a90951ce8420e8314c5] (.i), .b 15
    0x6214e541946528ea3296b4318c49daa4b189421285292539ca6490a9 [.l 15
    0x739ce7420e841d496252c3a12c531675296751ce941cc731c84, .l 31
    0xe5b9ef7bdd5936cd9eef5ad6b7bd6399d591a52357b5ce79d6d, .i, .i, .b 15
    0x310a8325654acc92a52b631696212c6a5274ad492a486490c9 [.i, .i, .i, .i, .i, .i, .i, .i,
    .i, .l 15 0x314a72ad26424a95294d6a5aa6398b5a12851d46494e8, .i, .l 31
    0x718f066d94ab611956d6bcf4cc663284b72a3a6e7a972, .i, .i, .i] (.i), .i, .l 31
    0x18d4b56f9b2186d9d68ced4b4ed3ce2f3c32727ca718b9d27254b, .l 15
    0xa711cea420e8415295254b4a94a4a56a5a10942506398e540867, .l 31
    0x12c5318d7c9d36ca54a4ed895edac6ad45c6d59d5ed6c1718a98d, .i, .i, .l 15
    0x5314a8321083a8c94294b7b1695294c630a95a12a39cc5410a6, .l 15
    0x5390e639caa41d2a5a58742d4b5216a5a52c41d2b39ce8414a6] (.i)] (.i)
private lemma ref_s22_1_3_1 : OddCoverRefuted ps_22_108_3 u_s22_1_3_1 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3_1
    (rfl : verifyCert 6 cert_s22_1_3_1 108 ps_22_108_3 u_s22_1_3_1
      19 true 0 [] = true)
private def u_s22_1_3_2 : List ℕ := filterNotResU 7 2 u_s22_1_3
private lemma hu_s22_1_3_2 :
    u_s22_1_3_2.Nodup ∧ (∀ x ∈ u_s22_1_3_2, x < 108) ∧
      ((true || Nat.ble (2 + 1) ((108 - 1 - 2) % 7)) = true ∨
        ∀ x ∈ u_s22_1_3_2, 108 - 1 - x ∈ u_s22_1_3_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_3 (Or.inl rfl)
private def cert_s22_1_3_2 : CoverCert :=
  .b 15 0x7295072a4c7524e93ad8952d6b639cc6316b5314751d2b419263a485390a4 [.l 15
    0x298c83a50749d07521475b18e6318d72d6b5a94a4a94742508414c4, .l 31
    0x85462f741b384e9384a93ade58ce69abdab6bd6b2949d36c2716c1aa, .l 31
    0x529cc4425393a95ae2f4c5b7ccfb79eceb9b52729d1ec7b9cd72e0c, .b 15
    0x2069411453ad27431894a96c7bd8b5ad4c52cca598aa2a12440cc4 [.i, .l 31
    0x222d349d483d58c4b51d7777cebd5d3b748c616742887a9c9, .l 31
    0x825af3ca4f9c253b5a99bc2bbf5b579c2d0961d0935ca72d0a, .i, .l 15
    0x390e729948429094a14c4316f62dab42d483b10851546298c5, .i, .b 15
    0x1434a86a295694b5495ad8f7ad6d4292c5b0a55154a22c84 [.i, .i, .l 31
    0x224c555efa45b9e52d4aeb75ac737a5270649905c1e9, .i, .l 31
    0x2479453275e76b7e38a57df9e63fad2ce6c992a2a85, .i, .b 15
    0x1445286b32d2a5a54b63dec5b52b5ad665194a1ad03 [.l 15
    0x20a839d2b3a5e85a94d4ad487a92a41d0841908, .b 15
    0x14452946621294b18f7b16e4258c3296a22d23 [.i, .l 15
    0x4990741d2979d0b52dcb51dc941ce832104, .i, .l 31 0x7bdb17cef0eb696b62d8cbff3bbdf183a4b,
    .b 15 0x14a52cab4294c5bdec5b92c5994b4ad04 [.l 15 0x290851d6752dcf7b96f3ace941d47, .i,
    .i, .l 31 0xaceb15e333a62dffdef1ce17395627, .b 15 0x5296b32d495294f7a9a96158a52904 [.i,
    .i, .i, .i, .i, .b 15 0x12a5b0eb5256a7bd4d49d6b52904 [.i, .i, .b 15
    0x4a96d42d4a53dea4a58c4a904 [.i, .i, .i] (.i), .i, .i, .i, .i] (.i)] (.i)] (.i), .l 31
    0x63a11861d9852d5dd2d797677a45ef83e4c, .l 15 0x419083950c3a56b6296a43d0b418e93a566, .i]
    (.i), .i, .i, .l 15 0x24c741507521e75ad4c4a9477ad0b3a4e8420e6, .i, .i, .i, .i, .i, .i]
    (.i), .i, .l 15 0x2c89495053ad2879d476bd4a5a5cd5a96751909220c4, .i, .i, .i, .i, .i]
    (.i), .i, .l 15 0x315244a0eb39ceb4254b535aa535695a96a4a9272a125414c4, .l 15
    0x310e61a0c84a14b5296962daa5a9894a928524ea2192739886, .l 31
    0x61dcc7c2138bad18d6b9bee31aead57d692c42934be4b8396a, .l 31
    0x38ed73e2f9d656aea37ce3b8ed73cb5df27bb2e999b43314d, .i] (.i), .l 31
    0x8ad6e7b1d0846139deb0e5f3be6f58d671b8daae94e906b9c75b5ad, .l 31
    0x645f1541b1846b5a4a95bf2f7e6718c62f0ada957c5f06462e6a20e, .l 15
    0x29d07425094a12752d4a5b1886318c5a92a421094250742107314a5, .l 15
    0x621d0641d274a9264a12c5316b52d4b629285a528421253a4c52a0e7, .i, .i, .l 31
    0xc6362f645cd8be179cab6d5ab8d66dbc5e9584e93841b07ce0a4b18c] (.i)
private lemma ref_s22_1_3_2 : OddCoverRefuted ps_22_108_3 u_s22_1_3_2 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3_2
    (rfl : verifyCert 12 cert_s22_1_3_2 108 ps_22_108_3 u_s22_1_3_2
      19 true 0 [] = true)
private def u_s22_1_3_3 : List ℕ := filterNotResU 7 3 u_s22_1_3
private lemma hu_s22_1_3_3 :
    u_s22_1_3_3.Nodup ∧ (∀ x ∈ u_s22_1_3_3, x < 108) ∧
      ((true || Nat.ble (3 + 1) ((108 - 1 - 3) % 7)) = true ∨
        ∀ x ∈ u_s22_1_3_3, 108 - 1 - x ∈ u_s22_1_3_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_3 (Or.inl rfl)
private def cert_s22_1_3_3 : CoverCert :=
  .b 15 0x45214a832106421274a9484ad69631ab6296c5996852d0851d07398c7414e8 [.l 15
    0x329cc831d063a50a528e942d6b4ad8b535685a16c3a96849d0641ca5, .i, .l 15
    0xa6298c7424e9425094a9096314c62d4a529685a949524e731ca731cc7, .l 31
    0xd625cd8ba0f9c614ad2b4be2dac5f5bad6ca9cab294a508adce8294e, .i, .i, .l 15
    0x721888424e7420ea42929634ca5ad4b5a98a4ad294a8ea324c629ce6, .b 15
    0x328ca541d264a0e95ace95258c6a94b72cac42d8951506418a7410e8 [.l 15
    0x29cc84a0e54a10a4a50a72d893ad4c62d295a10739c883a0e5, .i, .l 15
    0x3395274a1064a0cc5310a5356a5296b32d0859ce73a0a83a0c7, .i, .l 15
    0xe629cc742108419084256a5a96a5294752548424e9418e639906, .l 15
    0x5310e739cc83992859d095298b52d4961d0c52529428673a4c6, .i, .i, .b 15
    0x1908439d4639ceb5a0ea5adcb5b9855a16c4310641c8841108 [.i, .i, .i, .l 15
    0x318c73a8e739d4932d4c4294b4a52b5a986490a939d08, .i, .l 31
    0x2189aa96f7473a7c697fd35ece9b7cc6f264209ac5f0, .l 15
    0x6398a64b0e831ce94354b5292b3a92842d2a428a5320c7, .i, .i, .i, .i, .i, .i, .i] (.i), .i,
    .i, .i, .i] (.i), .l 31 0xc331ae8c20d8c2749c695ccb38c6796b5e95ad2779be2d83a0d735cf, .l
    31 0x46adae7c64f8425594ed5b6a989e318c5eeb9d2b4a522f7494f735ae, .l 15
    0x6729ce7321064a5284a9694b12c4ad8a52d655a9684210740cc6414c7] (.i)
private lemma ref_s22_1_3_3 : OddCoverRefuted ps_22_108_3 u_s22_1_3_3 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3_3
    (rfl : verifyCert 6 cert_s22_1_3_3 108 ps_22_108_3 u_s22_1_3_3
      19 true 0 [] = true)
private def u_s22_1_3_4 : List ℕ := filterNotResU 7 4 u_s22_1_3
private lemma hu_s22_1_3_4 :
    u_s22_1_3_4.Nodup ∧ (∀ x ∈ u_s22_1_3_4, x < 108) ∧
      ((true || Nat.ble (4 + 1) ((108 - 1 - 4) % 7)) = true ∨
        ∀ x ∈ u_s22_1_3_4, 108 - 1 - x ∈ u_s22_1_3_4) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_3 (Or.inl rfl)
private def cert_s22_1_3_4 : CoverCert :=
  .l 31 0xe96b98d83a2fa467694ed2a675acee9bc5317cc6d4a529274e107b1ce6b8cd
private lemma ref_s22_1_3_4 : OddCoverRefuted ps_22_108_3 u_s22_1_3_4 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3_4
    (rfl : verifyCert 3 cert_s22_1_3_4 108 ps_22_108_3 u_s22_1_3_4
      19 true 0 [] = true)
private def u_s22_1_3_5 : List ℕ := filterNotResU 7 5 u_s22_1_3
private lemma hu_s22_1_3_5 :
    u_s22_1_3_5.Nodup ∧ (∀ x ∈ u_s22_1_3_5, x < 108) ∧
      ((true || Nat.ble (5 + 1) ((108 - 1 - 5) % 7)) = true ∨
        ∀ x ∈ u_s22_1_3_5, 108 - 1 - x ∈ u_s22_1_3_5) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_3 (Or.inl rfl)
private def cert_s22_1_3_5 : CoverCert :=
  .l 31 0x16c6a5ae8c5af92e559de75a5f39e62f4cf2b7be293b4a928c25253dca731ad
private lemma ref_s22_1_3_5 : OddCoverRefuted ps_22_108_3 u_s22_1_3_5 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3_5
    (rfl : verifyCert 3 cert_s22_1_3_5 108 ps_22_108_3 u_s22_1_3_5
      19 true 0 [] = true)
private def u_s22_1_3_6 : List ℕ := filterNotResU 7 6 u_s22_1_3
private lemma hu_s22_1_3_6 :
    u_s22_1_3_6.Nodup ∧ (∀ x ∈ u_s22_1_3_6, x < 108) ∧
      ((true || Nat.ble (6 + 1) ((108 - 1 - 6) % 7)) = true ∨
        ∀ x ∈ u_s22_1_3_6, 108 - 1 - x ∈ u_s22_1_3_6) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s22_1_3 (Or.inl rfl)
private def cert_s22_1_3_6 : CoverCert :=
  .l 31 0x12c5b99083e0f8cab49d6b6a5ef1c6b38cead89e2b58c6d29cdee8adea6ad6e
private lemma ref_s22_1_3_6 : OddCoverRefuted ps_22_108_3 u_s22_1_3_6 19 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3_6
    (rfl : verifyCert 3 cert_s22_1_3_6 108 ps_22_108_3 u_s22_1_3_6
      19 true 0 [] = true)
private def cert_s22_1_3_sk : CoverCert :=
  .c 2
private lemma ref_s22_1_3_sk : OddCoverRefuted ps_22_108_3 u_s22_1_3 20 := by
  rw [ps_eq_22_108_3]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1_3
    (rfl : verifyCert 3 cert_s22_1_3_sk 108 ps_22_108_3 u_s22_1_3
      20 true 0 [] = true)
private lemma ref_s22_1_3 : OddCoverRefuted ps_22_108_2 u_s22_1_3 20 := by
  refine oddCoverRefuted_of_branch (L := 108) (symBroken := true)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s22_1_3.1 hu_s22_1_3.2.1 hu_s22_1_3.2.2 ?_ ref_s22_1_3_sk
  intro rn hrn
  rw [show activeRes 108 7 true u_s22_1_3 7 =
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3_2
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3_3
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3_4
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3_5
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3_6
  exact absurd hrn List.not_mem_nil
private def cert_s22_1_sk : CoverCert :=
  .c 2
private lemma ref_s22_1_sk : OddCoverRefuted ps_22_108_2 u_s22_1 21 := by
  rw [ps_eq_22_108_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22_1
    (rfl : verifyCert 3 cert_s22_1_sk 108 ps_22_108_2 u_s22_1
      21 false 0 [] = true)
private lemma ref_s22_1 : OddCoverRefuted ps_22_108_1 u_s22_1 21 := by
  refine oddCoverRefuted_of_branch (L := 108) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s22_1.1 hu_s22_1.2.1 hu_s22_1.2.2 ?_ ref_s22_1_sk
  intro rn hrn
  rw [show activeRes 108 5 false u_s22_1 5 =
    [(0, true), (1, false), (3, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1_3
  exact absurd hrn List.not_mem_nil
private def cert_s22_sk : CoverCert :=
  .b 15 (Nat.add 0xad6c6318c6318c5ad6c52d4b5a94a4a52942508420e739ca5314a42148318c62 (Nat.mul
    (Nat.add 0xc84214a5294c639ce741ce8425094a52a52d4b5296b5b16c5b18c5ad6b5ad6b5 (Nat.mul
    0x1084318 (Nat.pow 65536 16))) (Nat.pow 65536 16))) [.i, .i, .i] (.i)
private lemma ref_s22_sk : OddCoverRefuted ps_22_108_1 u_s22 22 := by
  rw [ps_eq_22_108_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s22
    (rfl : verifyCert 4 cert_s22_sk 108 ps_22_108_1 u_s22
      22 false 0 [] = true)
private lemma ref_s22 : OddCoverRefuted ps_22_108_0 u_s22 22 := by
  refine oddCoverRefuted_of_branch (L := 108) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s22.1 hu_s22.2.1 hu_s22.2.2 ?_ ref_s22_sk
  intro rn hrn
  rw [show activeRes 108 3 false u_s22 3 =
    [(0, true), (1, false)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s22_1
  exact absurd hrn List.not_mem_nil
private lemma refuted_22_108 :
    OddCoverRefuted (primeSpecsFrom 108 0) (List.range 108) 22 :=
  ps_eq_22_108_0 ▸ ref_s22

/-- **Critical Rank-22 Odd Jacobsthal Bound**: every odd integer $m \ge 1$ with
$\omega(m) = 22$ satisfies `jacobsthal m ≤ 108`. -/
theorem jacobsthal_odd_le_108_of_omega_eq_22 {m : ℕ} (hm : 1 ≤ m) (hodd : ¬ 2 ∣ m)
    (hω : ω m = 22) :
    jacobsthal m ≤ 108 :=
  jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_22_108 hm hodd hω

end Nat
