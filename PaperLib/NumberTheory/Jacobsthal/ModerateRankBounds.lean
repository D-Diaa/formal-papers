module

public import PaperLib.NumberTheory.Jacobsthal.CoveringDuality

/-!
# Moderate-Rank Odd Jacobsthal Covering Bounds

This module certifies linear-programming dual covering refutations for odd integers $m \ge 1$.
It establishes the sharp table $j(m) \le h_{k+1} / 2$ across $3 \le \omega(m) \le 20$, together
with a separate non-sharp auxiliary bound $j(m) \le 160$ at $\omega(m) = 23$ (strictly below
$h_{23} = 216$; ranks $k = 21, 22$ are not certified here).

## Main declarations

- `Nat.jacobsthal_odd_le_moderate`: for $3 \le k \le 20$ and odd $m \ge 1$ with $\omega(m) = k$,
  `jacobsthal m ≤ primorialJacobsthalVal (k + 1) / 2`.
- `Nat.jacobsthal_odd_le_160_of_omega_eq_23`: auxiliary non-sharp bound for odd $m \ge 1$ with
  $\omega(m) = 23$, proving `jacobsthal m ≤ 160`.
-/

public section

open scoped ArithmeticFunction.omega

namespace Nat

/-! ### Odd Covering Refutation for `k = 3`, `L = 5` -/
private def ps_3_5_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, true, Nat.pow 8192 3, Nat.pow 8192 2, 1)]
private def cert_3_5 : CoverCert :=
  .c 1
private lemma refuted_3_5 :
    OddCoverRefuted (primeSpecsFrom 5 0) (List.range 5) 3 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_3_5_0 = primeSpecsFrom 5 0)
    (rfl : verifyCert 3 cert_3_5 5 ps_3_5_0 (List.range 5) 3
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 4`, `L = 7` -/
private def ps_4_7_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, true, Nat.pow 8192 5, Nat.pow 8192 2, 1)]
private def cert_4_7 : CoverCert :=
  .l 15 0x1d6e53967
private lemma refuted_4_7 :
    OddCoverRefuted (primeSpecsFrom 7 0) (List.range 7) 4 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_4_7_0 = primeSpecsFrom 7 0)
    (rfl : verifyCert 3 cert_4_7 7 ps_4_7_0 (List.range 7) 4
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 5`, `L = 11` -/
private def ps_5_11_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, true, Nat.pow 8192 7, Nat.pow 8192 4, 1)]
private def cert_5_11 : CoverCert :=
  .l 31 0x365ac7b5dbf26b
private lemma refuted_5_11 :
    OddCoverRefuted (primeSpecsFrom 11 0) (List.range 11) 5 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_5_11_0 = primeSpecsFrom 11 0)
    (rfl : verifyCert 3 cert_5_11 11 ps_5_11_0 (List.range 11) 5
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 6`, `L = 13` -/
private def ps_6_13_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, true, Nat.pow 8192 7, Nat.pow 8192 6, 1),
   (11, true, Nat.pow 8192 11, Nat.pow 8192 2, 1)]
private def cert_6_13 : CoverCert :=
  .b 15 0x54adcf7b5ef6ad26 [.i, .i] (.i)
private lemma refuted_6_13 :
    OddCoverRefuted (primeSpecsFrom 13 0) (List.range 13) 6 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_6_13_0 = primeSpecsFrom 13 0)
    (rfl : verifyCert 4 cert_6_13 13 ps_6_13_0 (List.range 13) 6
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 7`, `L = 17` -/
private def ps_7_17_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, true, Nat.pow 8192 11, Nat.pow 8192 6, 1),
   (13, true, Nat.pow 8192 13, Nat.pow 8192 4, 1)]
private def cert_7_17 : CoverCert :=
  .b 15 0x43254e739cf7b9ce524a4 [.i, .i] (.i)
private lemma refuted_7_17 :
    OddCoverRefuted (primeSpecsFrom 17 0) (List.range 17) 7 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_7_17_0 = primeSpecsFrom 17 0)
    (rfl : verifyCert 4 cert_7_17 17 ps_7_17_0 (List.range 17) 7
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 8`, `L = 20` -/
private def ps_8_20_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, true, Nat.pow 8192 11, Nat.pow 8192 9, 1),
   (13, true, Nat.pow 8192 13, Nat.pow 8192 7, 1),
   (17, true, Nat.pow 8192 17, Nat.pow 8192 3, 1),
   (19, true, Nat.pow 8192 19, Nat.pow 8192 1, 1)]
private def cert_8_20 : CoverCert :=
  .b 15 0x299095318d739ce63189420c6 [.l 15 0x83252e63dcc6a4e7, .l 15 0xe75256d5b18b52507]
    (.i)
private lemma refuted_8_20 :
    OddCoverRefuted (primeSpecsFrom 20 0) (List.range 20) 8 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_8_20_0 = primeSpecsFrom 20 0)
    (rfl : verifyCert 4 cert_8_20 20 ps_8_20_0 (List.range 20) 8
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 9`, `L = 23` -/
private def ps_9_23_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, true, Nat.pow 8192 13, Nat.pow 8192 10, 1),
   (17, true, Nat.pow 8192 17, Nat.pow 8192 6, 1),
   (19, true, Nat.pow 8192 19, Nat.pow 8192 4, 1)]
private def cert_9_23 : CoverCert :=
  .b 15 0x10a74252a535ce6b9cd4ad4941ca3 [.l 31 0x3671af7fffffb6959ca, .l 31
    0x6b634b679fff2f59cd6e] (.i)
private lemma refuted_9_23 :
    OddCoverRefuted (primeSpecsFrom 23 0) (List.range 23) 9 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_9_23_0 = primeSpecsFrom 23 0)
    (rfl : verifyCert 4 cert_9_23 23 ps_9_23_0 (List.range 23) 9
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 10`, `L = 29` -/
private def ps_10_29_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, true, Nat.pow 8192 17, Nat.pow 8192 12, 1),
   (19, true, Nat.pow 8192 19, Nat.pow 8192 10, 1),
   (23, true, Nat.pow 8192 23, Nat.pow 8192 6, 1)]
private def cert_10_29 : CoverCert :=
  .b 15 0x3214a73a10b52d6b5314b5ad6b420e729483 [.l 31 0x3a319def9f77ffcfef3851b0, .l 15
    0x31d08525ac7b5af5b54b428c6] (.i)
private lemma refuted_10_29 :
    OddCoverRefuted (primeSpecsFrom 29 0) (List.range 29) 10 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_10_29_0 = primeSpecsFrom 29 0)
    (rfl : verifyCert 4 cert_10_29 29 ps_10_29_0 (List.range 29) 10
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 11`, `L = 33` -/
private def ps_11_33_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, true, Nat.pow 8192 17, Nat.pow 8192 16, 1),
   (19, true, Nat.pow 8192 19, Nat.pow 8192 14, 1),
   (23, true, Nat.pow 8192 23, Nat.pow 8192 10, 1),
   (29, true, Nat.pow 8192 29, Nat.pow 8192 4, 1),
   (31, true, Nat.pow 8192 31, Nat.pow 8192 2, 1)]
private def cert_11_33 : CoverCert :=
  .b 15 0x3210c639ce84a52b5a92952d6b5252839ce629082 [.b 15 0xe6521896a1ee7bdcf4b94c428c7 [.l
    15 0x1274212c4b1ad631685a4e6, .c 1, .c 1, .i, .l 15 0x1074a94b5358c62d69524e7] (.i), .b
    15 0xe74254d5b9af739ec72d6a420e7 [.l 15 0x84a96d631ef7b18b6a4eb, .i, .i] (.i)] (.i)
private lemma refuted_11_33 :
    OddCoverRefuted (primeSpecsFrom 33 0) (List.range 33) 11 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_11_33_0 = primeSpecsFrom 33 0)
    (rfl : verifyCert 5 cert_11_33 33 ps_11_33_0 (List.range 33) 11
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 12`, `L = 37` -/
private def ps_12_37_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, true, Nat.pow 8192 19, Nat.pow 8192 18, 2),
   (23, true, Nat.pow 8192 23, Nat.pow 8192 14, 1),
   (29, true, Nat.pow 8192 29, Nat.pow 8192 8, 1),
   (31, true, Nat.pow 8192 31, Nat.pow 8192 6, 1)]
private def cert_12_37 : CoverCert :=
  .b 15 0x2194a631cc83a1084a92a4a92b525094250839ce629041 [.b 15
    0x31d084a98c6b5ef7bdcd63149424c6 [.l 31 0x3f10bd75ceffbff76b4e61e7, .l 15
    0x1cca5b18d6bdef7b9cd5a509, .l 15 0x49d085310d639ac61d8a41cc9] (.i), .b 15
    0x6325095318e6bdef7b5ac5a94931cc5 [.l 31 0x4e12b739deffffcf317b51af, .l 31
    0x6d63595f15ef79dd6299bc510, .l 31 0x536dd8d3daff7fecd7349ca0a, .l 15
    0x39129431ac639cd63d8a52148, .i] (.i)] (.c 1)
private lemma refuted_12_37 :
    OddCoverRefuted (primeSpecsFrom 37 0) (List.range 37) 12 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_12_37_0 = primeSpecsFrom 37 0)
    (rfl : verifyCert 5 cert_12_37 37 ps_12_37_0 (List.range 37) 12
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 13`, `L = 45` -/
private def ps_13_45_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, true, Nat.pow 8192 23, Nat.pow 8192 22, 2),
   (29, true, Nat.pow 8192 29, Nat.pow 8192 16, 1),
   (31, true, Nat.pow 8192 31, Nat.pow 8192 14, 1),
   (37, true, Nat.pow 8192 37, Nat.pow 8192 8, 1),
   (41, true, Nat.pow 8192 41, Nat.pow 8192 4, 1),
   (43, true, Nat.pow 8192 43, Nat.pow 8192 2, 1)]
private def cert_13_45 : CoverCert :=
  .b 15 0x210864218a63a0e83a0e842509421094a50942108420e7318a520c41 [.b 15
    0xc5399285298c6b9cf7bdee6b58c5290932086 [.b 15 0x311093258b73def7bdee5b12652086 [.i, .l
    15 0x1d2839989531ec7bd695a0a6, .l 15 0x18c85a58f731ec5298842127, .i, .i, .i, .i] (.i),
    .i, .i, .l 15 0x2a4875a54a6316d735cc5a16a418c9, .i] (.i), .b 15
    0xa63a1094a96d6b9cf6b5ee7358a5212841cc5 [.l 15 0x4290652d2c52dcd6318962d0952887, .l 31
    0x5c2308dadbb7bfafffbbdedb37bdb1, .l 15 0x229083a94b631ad7358c5a94752123] (.i)] (.c 1)
private lemma refuted_13_45 :
    OddCoverRefuted (primeSpecsFrom 45 0) (List.range 45) 13 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_13_45_0 = primeSpecsFrom 45 0)
    (rfl : verifyCert 6 cert_13_45 45 ps_13_45_0 (List.range 45) 13
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 14`, `L = 50` -/
private def ps_14_50_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, false, Nat.sub (Nat.pow 8192 23) 1, 0, 2),
   (29, true, Nat.pow 8192 29, Nat.pow 8192 21, 2),
   (31, true, Nat.pow 8192 31, Nat.pow 8192 19, 2),
   (37, true, Nat.pow 8192 37, Nat.pow 8192 13, 1),
   (41, true, Nat.pow 8192 41, Nat.pow 8192 9, 1),
   (43, true, Nat.pow 8192 43, Nat.pow 8192 7, 1),
   (47, true, Nat.pow 8192 47, Nat.pow 8192 3, 1)]
private def cert_14_50 : CoverCert :=
  .b 15 0x4318c64214c6318e73a0e842107420e83a1094a5094210839ce72948420c42 [.b 15
    0x3294e74254a5ad8d6bdcf73dcd6316b4290731c84 [.l 31 0x567354a74cdefdeef5ccfeb5b6f09a314b,
    .l 15 0x865154d5256f739ae7b98d5252a2a52a, .l 31 0x176849f49575cdffffbefdba4e539220e, .l
    31 0x498f64dd9ce2bcfe7ffbff1aa52b37b1b2, .l 15 0x1235a90762d4e5b1ef6b1aa5b0e94ac68]
    (.i), .b 15 0x84319074a54a5b1ce6bdef7b5cd6314a4a0e831884 [.l 15
    0x14a65156e52d6f6b5ad7396b5a5293252a, .l 15 0x1c8949d0a529ac5bded5358c524eb49104, .l 15
    0x420c83a90a62d6c7318e5ad6c51d4739908] (.i)] (.c 1)
private lemma refuted_14_50 :
    OddCoverRefuted (primeSpecsFrom 50 0) (List.range 50) 14 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_14_50_0 = primeSpecsFrom 50 0)
    (rfl : verifyCert 5 cert_14_50 50 ps_14_50_0 (List.range 50) 14
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 15`, `L = 53` -/
private def ps_15_53_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, false, Nat.sub (Nat.pow 8192 23) 1, 0, 2),
   (29, true, Nat.pow 8192 29, Nat.pow 8192 24, 2),
   (31, true, Nat.pow 8192 31, Nat.pow 8192 22, 2),
   (37, true, Nat.pow 8192 37, Nat.pow 8192 16, 1),
   (41, true, Nat.pow 8192 41, Nat.pow 8192 12, 1),
   (43, true, Nat.pow 8192 43, Nat.pow 8192 10, 1),
   (47, true, Nat.pow 8192 47, Nat.pow 8192 6, 1)]
private def cert_15_53 : CoverCert :=
  .b 15 (Nat.add 0x8c8421486318c739ce739d0839ce839ce842109424e839d0831cc62908421042 (Nat.mul
    0x21 (Nat.pow 65536 16))) [.b 15 0x10c631d084296b5b5ae6bdef6adac5ad494a50731ca5 [.b 15
    0x32d093a9096b9af7bd8e7b96a5294349c84 [.l 15 0x2a0ea4a16f5bdcf6b9ec5b12a398e5, .b 15
    0x19694a16a63def7b5ef6298a4a4c4 [.i, .l 15 0x54956a4a9cd7ad8d5bcea52946, .i, .i, .l 15
    0x4b9683b5ed6b9ac6b58e79901, .l 31 0x6d6ef9fffede7fefcef19c950, .i, .l 31
    0x8b692e5f58b6b389f311a366e] (.i), .b 15 0xda95a92872def7b1ee52d8a130c8 [.i, .i, .i, .i,
    .i, .i, .i, .l 15 0x84a5ab4298a6392e7294c41cc6, .l 31 0x72147bbb7ffff5fc2daae9d1, .i]
    (.i), .l 15 0x49d2649d4a4b56b5b9ec53148520c8, .i, .i, .i] (.i), .b 15
    0x494a4595ad5a9cf6bdcb7b98a6a5682194a [.l 31 0x322ebaadcadbbfbeffe959b09ca75, .b 15
    0x28c353dac4b9ef725ac5b14d3956a [.i, .l 15 0x420a86a56c73dc95b16e518ea, .l 31
    0xaae16e6afbd7e17cd79a7aab5, .i, .i, .i, .i, .i, .i] (.i), .i, .l 31
    0x7c5d5a5735aeb9dc6b76bc9ef6422e, .i, .i, .i] (.i), .b 15
    0x1c6b524eb5b1ce73def63dce6212c50d24 [.l 31 0x473094a98d72fff5bb7f5e569a30e, .l 15
    0x6949d895396f7bd6f7b58a32c88, .i, .i, .l 15 0x1cab3a96c7b96f7bd6e625684a484, .l 31
    0x5558a4abba739cff31fd5e94a5a8c, .l 15 0x2c8b4a949731ef7bd8e5a96a58d86] (.i), .l 15
    0x949c884a94b5bdce73def7ad8e6196631506, .b 15 0x1952452d48635ee6bdef735ac4acc952c87 [.i,
    .l 15 0x15065a12c63deb6bdc9628ea3a523, .l 15 0x29d665ad2b735ec6bdad6252649d26, .l 15
    0x19645a96a53d6f7bdec7a54b4ac8b, .l 15 0x215094b10c6bd8d7bdcc52d2952ca9, .l 15
    0x318a93a9675b9af6bd4e7ad2b3a4a7, .i] (.i)] (.i), .b 15
    0x290c641d085294c6356f73dee7b1ac6294a4a0e7318a4 [.l 31
    0xf825cbb3b1ed63dfef7fde7b17a56314be71, .b 15 0x21c895a50a639ce7bdef6b9cc5212b49104 [.l
    15 0x10894a5696396f7bd8e7b16a3a8a7, .i, .l 15 0x42cab4a96c5316e6b58c5a12942927, .l 15
    0x32c8a4ace9731ef73d8e4996959165] (.i), .b 15 0x61992352d495b98d63def735ab529094b0a7 [.l
    31 0x8226cbc2dac7b73c7f4fc4db57ce29, .i, .l 31 0x83b29adeb3af6dff7f5a952b59612f, .l 31
    0x432138de39cff3bffb98ada729e192, .l 15 0x529cea4ad495b58d7316c62529420a7, .i, .i] (.i)]
    (.i)] (.l 15 (Nat.add 0x9ce8321284a12a5292b52d4a5292b4a54b5b18c5ad2c5ad6b5292841d0841483
    (Nat.mul 0x52 (Nat.pow 65536 16))))
private lemma refuted_15_53 :
    OddCoverRefuted (primeSpecsFrom 53 0) (List.range 53) 15 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_15_53_0 = primeSpecsFrom 53 0)
    (rfl : verifyCert 7 cert_15_53 53 ps_15_53_0 (List.range 53) 15
      false 0 [] = true)

/-! ### Odd Covering Refutation for `k = 16`, `L = 59` -/
private def ps_16_59_1 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, false, Nat.sub (Nat.pow 8192 23) 1, 0, 2),
   (29, false, Nat.sub (Nat.pow 8192 29) 1, 0, 2),
   (31, true, Nat.pow 8192 31, Nat.pow 8192 28, 2),
   (37, true, Nat.pow 8192 37, Nat.pow 8192 22, 2),
   (41, true, Nat.pow 8192 41, Nat.pow 8192 18, 2),
   (43, true, Nat.pow 8192 43, Nat.pow 8192 16, 1),
   (47, true, Nat.pow 8192 47, Nat.pow 8192 12, 1),
   (53, true, Nat.pow 8192 53, Nat.pow 8192 6, 1)]
private def ps_16_59_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1) :: ps_16_59_1
private lemma ps_eq_16_59_0 : ps_16_59_0 = primeSpecsFrom 59 0 := rfl
private lemma ps_eq_16_59_1 : ps_16_59_1 = primeSpecsFrom 59 1 := rfl
private def u_s16 : List ℕ := List.range 59
private lemma hu_s16 :
    u_s16.Nodup ∧ (∀ x ∈ u_s16, x < 59) ∧
      ((false : Bool) = true ∨ ∀ x ∈ u_s16, 59 - 1 - x ∈ u_s16) :=
  nodup_lt_sym_range 59
private def u_s16_0 : List ℕ := filterNotResU 3 0 u_s16
private lemma hu_s16_0 :
    u_s16_0.Nodup ∧ (∀ x ∈ u_s16_0, x < 59) ∧
      ((false || Nat.ble (0 + 1) ((59 - 1 - 0) % 3)) = true ∨
        ∀ x ∈ u_s16_0, 59 - 1 - x ∈ u_s16_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s16 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s16_0 : CoverCert :=
  .b 15 0x18a62a0e83a52a5316c639cf73dcd6358b52d29420e729ca5 [.b 15
    0x10882a54a4a96c6bdcf7bde97316a52d45498a6 [.b 15 0xc83a50b5b1ef6b9ef639895b14a31cc4 [.l
    31 0x49f28573dc7f76fe6f99cf33841d2, .i, .i, .i, .l 31 0x2a529ca5defadcff79a9eb3aab96e,
    .i, .l 31 0x1ceacb4edff58befb8f4b128be2b, .i, .i] (.i), .b 15
    0xc94a1485358d739ef7b9aa531474a105 [.i, .b 15 0x19485198e5b5ef7bde94b14742145 [.i, .i,
    .l 15 0x5256a3a96a7b5ed6156851548, .i, .l 31 0x127d2308ceb8c7f7674f186b60d, .l 15
    0x5a1075a9cf639ab5b10c42108, .i, .i] (.i), .i, .i, .l 31
    0x2a778ef12effbaff7159d69c6b9c5, .l 31 0x32b57d6b29f3bfef3fd7d30d94e2d, .i, .i, .i]
    (.i), .b 15 0x64916a5a14a6bdef7b1eb3ad4b234c7 [.l 31 0x32d28ced3ddb9be63f8cc2927d591, .l
    31 0x2ada56f5bdbbbeead9e62f5bc6e8, .l 31 0x3ed4a4d99ae79be6f16c52548d9d2, .i, .i, .l 15
    0x15274252a6318e7b18c4a9684acca, .c 1, .l 31 0x36f49d3d6ee7beeff57d3ed38c571, .b 15
    0x74358d3a5ce7bdee7998c6b8e6 [.c 1, .c 1, .i, .c 1, .c 1] (.i), .l 15
    0x15094ad0b4b5cc7b1ee53548434e9, .c 1] (.i), .l 15 0x10c74a18a529ac6bdee5bdce531675acc9,
    .b 15 0xc43a9096a58e63def5b9ec6352b3a4a6 [.i, .l 31 0x1afbd69bb6bbeffebfef772d4988, .i,
    .i, .i, .l 15 0x18c851d285b18e6b9cf5ad694a50a, .i, .i, .l 15
    0x10639d095b5cc5398f79d68520e7] (.i), .l 15 0x38d093ad494318d635af5b52a5a5093a8c6, .l 15
    0x420e93a5674294d631ac53528528e8514e8] (.i), .b 15
    0xd07495075218c731ee73dcd6b98b3a90731d07 [.b 15 0xc63990751dae6b5af73d6f528e842508 [.l
    31 0x425283a3bedb7de7b3a749f19ba8f, .l 15 0x29cc962d497312b6b1af429294a8a6, .i, .i, .i,
    .i, .i, .l 31 0x6b16ea4312c7359bf7d79e2347c5f2, .i, .i, .l 31
    0x39f1641b9d6396f5fd9fe63164a71] (.i), .b 15 0x294a5284316f63daf731ac59966398e6 [.i, .l
    15 0x29cc9420eb4b9ca739295216951ce8, .l 31 0x32329e211dcbbedfffab72907b9b3, .b 15
    0x10a49ceb73def63d6e5adc5418e7 [.l 15 0x419295a5ca639ad5a94a3a4c7, .i, .l 31
    0xab9f86da5fc72ddaf2d3a462e, .i, .i, .l 15 0x3952a3318f7b5cc5adea498c8, .l 15
    0x4190c62d0f6b18e62d6751ce7, .l 15 0x25ab42daf5b18f7b16c39127] (.i), .i, .l 15
    0x1d05420ec6b1e97b90c4a50c52d27, .l 15 0x4a0e9424ed4b5ae5b56c51d68518c7, .i, .i, .i, .i]
    (.i), .l 15 0xe74950852d4e635af7b96e5a548428c6, .i, .l 15
    0x21093a4e95314b7318d5b96a5252939ce7, .i, .l 15 0x18e851cea531cc739ae5adc84a5082a107]
    (.i), .b 15 0x1ca42208b5292c6356e6bdee6b58c5250b51104 [.b 15
    0x123329496adce7b98f7b98b72ce959564 [.i, .l 15 0x24884ad0a6b98e5bdee635863a8a9, .i, .i,
    .i, .i, .i, .i, .i, .i] (.i), .l 15 0x125314eb4a9895bdaf7396d7312a32488, .l 15
    0x1ce55292b5216d639ce6bd6b3a1693a0c6, .l 15 0x398e95254b52d6c5b1ad6ad6b5a52841921, .l 15
    0xe6328ec4b1ed7bdae7bd2e5a56852883, .l 15 0x20e43ad0c5a98d739ac7b92c5a908420e4, .b 15
    0xa72386b5a94c6b1ef7b9a95a94b61124 [.i, .i, .i, .c 1, .i, .l 15
    0xc723d8e631cd7bdee7a1296b523, .l 15 0x320a84a96b6a98d6b5ab7292a4a145, .i, .i, .i, .i]
    (.i)] (.i), .b 15 0x248a51d0952d8c63dee7358d7258d5954629906 [.l 31
    0x131a3ecf9ee5deeabfeeb99865d36420e, .l 31 0x49ef946b5a6717cef38bdad5b4e77a39cf, .l 15
    0x150742ce952d8d739ac6b12b6214939d05, .l 15 0x20aa3ad4a6b16d73dad6a56b5250829907, .b 15
    0x125524ca5254e73d8d7b9ea7254931925 [.i, .l 31 0x228f8d295be795dfb34e6a758c1d1, .i, .i,
    .l 15 0x5152832d6a5b1eb631ec5a94a51526, .i, .i, .l 15 0x24cb699285ad6e5b5ad4bda951527,
    .i, .i] (.i), .b 15 0xe152d2a49d8b7bdec7bdcc7acae2a0e6 [.l 31
    0x237b4a93ccffffe3fac7f1d531af, .i, .i, .i, .i, .i, .i, .i, .i, .i, .l 15
    0x498e94ad48629ae6adec5b1283a4e6] (.i), .l 31 0x2df09b693bd2bece73bd669bb46f0649cb]
    (.i), .b 15 0x31d0831d46635cb7bdcf73dcf6ad2a4a1084a068 [.i, .i, .l 15
    0x14e92a1695b56c6b98d6394a5250641cc5, .l 31 0x35cd8370dc675affb5ffff578ca529ccee, .i, .l
    15 0x29d0639d0a43569635ad63549625093a0a5, .i] (.i)] (.i)
private lemma ref_s16_0 : OddCoverRefuted ps_16_59_1 u_s16_0 15 := by
  rw [ps_eq_16_59_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s16_0
    (rfl : verifyCert 7 cert_s16_0 59 ps_16_59_1 u_s16_0
      15 true 0 [] = true)
private def u_s16_2 : List ℕ := filterNotResU 3 2 u_s16
private lemma hu_s16_2 :
    u_s16_2.Nodup ∧ (∀ x ∈ u_s16_2, x < 59) ∧
      ((false || Nat.ble (2 + 1) ((59 - 1 - 2) % 3)) = true ∨
        ∀ x ∈ u_s16_2, 59 - 1 - x ∈ u_s16_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s16 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s16_2 : CoverCert :=
  .b 15 0x218a631d084a54b5b18d6b9cf7bdcd6b18b52929420e7314c4 [.b 15
    0x38d2a41d295256d7b5ee7b5ef5b98c32ce639ce6 [.l 31 0x40d29ce729571ffff3ff6759c372d831cc,
    .l 15 0x1909419485a94f6b58e6b12e59d872a4e6, .i, .i, .i, .l 15
    0x299075212d52dac735ac42d894a106320e4, .i] (.i), .b 15
    0x31ca6324cb6312d6358f73dec6b18a4a10a49123 [.l 15 0x1d06320e94b1696b5af7396c7292b3a4a8,
    .l 15 0x39d054a90c5a56c5b5cd6b14b41d6839cc5, .l 15
    0x399095252b52d6b631ac5ad4a5252942121, .l 15 0x20c7328eb4b5cc7b96d7b50c59d49524a4, .l 31
    0x6364b8da56cdb5ade379f5e349ce327b589, .b 15 0x18c82bcca6b5ab7b1ef7b5884a12b48ce3 [.i,
    .i, .c 1, .i, .l 31 0x3d8d5fb3fd63fbffff7cca34cda45, .l 15
    0x7320e94b16a6a9cd625aa5a52939925, .l 15 0x63a52b3a56862d6d6a56a5212939927, .i, .i, .i,
    .i] (.i), .l 31 0x3a2d8ce93e5ffcef77fe6676a5dd28ae8b] (.i), .b 15
    0x394a93256b5298c5b9cf7b9cb6314a5ad2649487 [.b 15 0x24aa59d6c539cf5b9ef6ad8a5298849ce4
    [.i, .i, .i, .l 31 0x2e578ef33f7ffbf73569d29d63da5, .i, .i, .i, .i, .i] (.i), .b 15
    0x1066116b5254c73def7b96a4a96b230c8 [.c 1, .i, .i, .i, .c 1, .b 15
    0x1276b1ac4adef7bdef5a58d63508 [.i, .i, .i] (.i)] (.i), .l 31
    0x256a756b6c4f5cc7fffc77fac62567494a, .i] (.i)] (.i)
private lemma ref_s16_2 : OddCoverRefuted ps_16_59_1 u_s16_2 15 := by
  rw [ps_eq_16_59_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s16_2
    (rfl : verifyCert 7 cert_s16_2 59 ps_16_59_1 u_s16_2
      15 false 0 [] = true)
private def cert_s16_sk : CoverCert :=
  .l 15 (Nat.add 0xa509429295296b5ad2a5b18c5a96c6356c52d4b5b16b5292a4252a420e7394a3 (Nat.mul
    0x108531ce83 (Nat.pow 65536 16)))
private lemma ref_s16_sk : OddCoverRefuted ps_16_59_1 u_s16 16 := by
  rw [ps_eq_16_59_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s16
    (rfl : verifyCert 3 cert_s16_sk 59 ps_16_59_1 u_s16
      16 false 0 [] = true)
private lemma ref_s16 : OddCoverRefuted ps_16_59_0 u_s16 16 := by
  refine oddCoverRefuted_of_branch (L := 59) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s16.1 hu_s16.2.1 hu_s16.2.2 ?_ ref_s16_sk
  intro rn hrn
  rw [show activeRes 59 3 false u_s16 3 =
    [(0, true), (2, false)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s16_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s16_2
  exact absurd hrn List.not_mem_nil
private lemma refuted_16_59 :
    OddCoverRefuted (primeSpecsFrom 59 0) (List.range 59) 16 :=
  ps_eq_16_59_0 ▸ ref_s16

/-! ### Odd Covering Refutation for `k = 17`, `L = 66` -/
private def ps_17_66_1 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, false, Nat.sub (Nat.pow 8192 23) 1, 0, 2),
   (29, false, Nat.sub (Nat.pow 8192 29) 1, 0, 2),
   (31, false, Nat.sub (Nat.pow 8192 31) 1, 0, 2),
   (37, true, Nat.pow 8192 37, Nat.pow 8192 29, 2),
   (41, true, Nat.pow 8192 41, Nat.pow 8192 25, 2),
   (43, true, Nat.pow 8192 43, Nat.pow 8192 23, 2),
   (47, true, Nat.pow 8192 47, Nat.pow 8192 19, 2),
   (53, true, Nat.pow 8192 53, Nat.pow 8192 13, 1),
   (59, true, Nat.pow 8192 59, Nat.pow 8192 7, 1),
   (61, true, Nat.pow 8192 61, Nat.pow 8192 5, 1)]
private def ps_17_66_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1) :: ps_17_66_1
private lemma ps_eq_17_66_0 : ps_17_66_0 = primeSpecsFrom 66 0 := rfl
private lemma ps_eq_17_66_1 : ps_17_66_1 = primeSpecsFrom 66 1 := rfl
private def u_s17 : List ℕ := List.range 66
private lemma hu_s17 :
    u_s17.Nodup ∧ (∀ x ∈ u_s17, x < 66) ∧
      ((false : Bool) = true ∨ ∀ x ∈ u_s17, 66 - 1 - x ∈ u_s17) :=
  nodup_lt_sym_range 66
private def u_s17_0 : List ℕ := filterNotResU 3 0 u_s17
private lemma hu_s17_0 :
    u_s17_0.Nodup ∧ (∀ x ∈ u_s17_0, x < 66) ∧
      ((false || Nat.ble (0 + 1) ((66 - 1 - 0) % 3)) = true ∨
        ∀ x ∈ u_s17_0, 66 - 1 - x ∈ u_s17_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s17 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s17_0 : CoverCert :=
  .b 15 0x194a6318c84a1095294c6b5ad739cf735ac62d4a4a108418e639484 [.b 15
    0x190641ceb42d8e62daf63def7b568628e95290441886 [.l 31
    0x17473a139c6dccdffcdfbbcb678fb62b282d8a, .b 15 0x9328ab5ad6e5b9cf5bdef5a96a5a96a31cc5
    [.i, .l 15 0x1085218a5a96e639ed72d885290841d46, .i, .i, .b 15
    0x93196b5b5cb7b9ef7bd8a5ad6c498e5 [.i, .i, .c 1, .i, .i, .l 15
    0x1274292d625af739ab6316d41907, .i, .i, .l 31 0x170942f2e6778d7ffc9ce946a5b2] (.i), .l
    15 0x16669d6a4356d6b5cf625ec4252841cc8, .i, .i, .l 15
    0xc65254942d4b735cc525ca3a148418e7, .i] (.i), .b 15
    0x73952759d8b6adaf7bdef729aa429681a4c8 [.i, .i, .i, .i, .i, .i, .i, .l 15
    0x10749d6a4a1cb6adad7358c5952839ce9, .b 15 0x8419065b96e639ef7bde861d2b3a4c7 [.i, .i, .l
    31 0xa91e39fe7f9de3ffe4ab8dcace, .l 15 0xe64b50a4b54d6bdec5b1894a187, .i, .i, .i, .i]
    (.i), .l 15 0xc7521296318d5bdad6396d421873ace9, .i] (.i), .b 15
    0xe8419095adec731cd6bdea33d8d3b1074a487 [.i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .i]
    (.i), .l 15 0xc7418e84ad2d629ae6bdcf62dea5350931ca5, .i, .l 15
    0x1ce64a90a4ad684ad8d6b1c85b1084a50848cc7] (.i), .b 15
    0x18a64110a528ea6216d73dee5bdab6398b42ce6418e6 [.l 31
    0x1e89d9d1cbf7aeb6dffef7edfb3fbde906420e, .b 15 0x82a4685a90a6adcf7bdee62d8b61d67494e5
    [.i, .l 15 0x210929d08531695b5cd5b1295214949ca5, .l 31
    0x28fbb9d884b76d637afdf98be294851cc, .b 15 0x72a8eb49d8973def7b98d5bd6649907 [.l 15
    0x1484256842dcd6b96f5a98c3a4e5, .i, .i, .i, .i, .l 15 0x1dc84a10a49d4e7b16d5ad8851cc6,
    .l 15 0x10b4212c62d6f7b18962968624c6, .l 31 0x10b5377ac75ff6399febd98a20b] (.i), .l 15
    0x14641d083356c6bdad6354e4a94b424e8, .l 31 0x21184274adeb8c73bae6a77a5a77ad5ec, .l 15
    0x24ea39d494314b631cc7354a5216849ca3, .i, .i, .i, .l 15
    0x88325295292a5b9ee6318b5acec41ca6] (.i), .b 15 0x6318c95296a5a96f7bd6f7b96e5ad6a328c9
    [.i, .i, .l 15 0xe629d2a41d6e531ae63d6a6214a3a0a5, .i, .i, .l 15
    0x106320e95216f4b1ee6b58b6a14b3b0ca, .b 15 0x63992c52d4b63def7bdeb7356b598e9 [.i, .i, .l
    15 0x1252994a4a9ef7b18e6392b42505, .i, .i, .i, .i, .i, .c 1] (.i), .i, .i, .l 15
    0xc93a1294a90c5bdaf7b1cb5ad2c3a907] (.i), .l 31
    0x14c5c274bda3cc5fbdef39fbeb959ce8f73a6c, .l 15
    0x1ce34a0ea4a12c5a1cc7358c5258b4a929414e7, .i, .l 31
    0x18b73650d5afebe3fcf6bbca5f53b4e2e6460b] (.i), .b 15
    0x1ca749d084292b63dae6bdef7b9ce5218a3a90a31502 [.l 31
    0x22c8c610956b7feffaf6f7de557aad9d4739f1, .l 31 0xf6462f9de95bffd5fffbfd7f77fd9967c5af,
    .i, .l 15 0x20c841d094a54b5ad4c62d8a6a52b59d2839ce3, .l 31
    0x1b07ca2f85e34d77f8ef2fce6e93b36118c1aa, .l 15 0xe6499465b96d6b1ed7b58d7b52a5a14849507,
    .b 15 0xe6424c942ceb63d8d7bdee7b96c4992a39106 [.i, .i, .i, .i, .i, .l 31
    0x1ed9dd8f6df77febfffdfff959b1b320b, .l 31 0x3dd284a34a73b8ddf5cb52d9c32377be0d, .i, .i,
    .i, .l 15 0x18e63ad0b4ad6a7b1ac7b54a4a92739924] (.i)] (.i), .b 15
    0x3a506328ca631495b52c63ded629ac4a98d4996632127 [.l 15
    0x20c6314e9529486ad4c6b56c6a94c42ce831ca9, .l 15
    0x1d071a92852d0a7296d6354b5a50d52147424a6, .l 15
    0x1ca7421275310952d6d6b16b6a90a5210b1a107, .l 15
    0x24e6324ea4a96a6b16d6b54c69d4a4a0e5318e8, .l 15
    0x24c8325685354c6350d6356b5a94a5ad08318e7, .l 15
    0xca495655316a5adab7bd6d5b14b6a4ab2a546, .l 15
    0x18e63210a5a52a5ad6d6350f62d4e4a1683a4c9] (.i), .b 15
    0xd043a90a3a9885b9ce7bdef6b9af62d2a4a1084a0a7 [.i, .i, .l 31
    0xf645d86d3f7d7f5feffd6efef5ada6f8c5ae, .l 31 0x20f6ba8db576caf7bde7b3fe7ad3a4a1084970,
    .b 15 0xc821d493256a73dcf73dac7b1675a1264a0c7 [.i, .l 31
    0x25ed8c6569529af6399e52f795e57735ce, .i, .i, .i, .l 15
    0x1d074310662d69639ac731ed529093a0e7, .l 15 0xa832d065a1cf5bdee6bd8d598e65a4e7, .l 15
    0x1d073a0ab4a96d6b18c5bd095ad0a3a0a7, .i, .i, .i] (.i), .l 31
    0x1f05523485a52cff98d7f7fd6f78e61b574d90, .l 31
    0x16d7ca2f65e74e6fb8efb3ff6e72c3def9b9ee] (.i)] (.i)
private lemma ref_s17_0 : OddCoverRefuted ps_17_66_1 u_s17_0 16 := by
  rw [ps_eq_17_66_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s17_0
    (rfl : verifyCert 7 cert_s17_0 66 ps_17_66_1 u_s17_0
      16 true 0 [] = true)
private def u_s17_1 : List ℕ := filterNotResU 3 1 u_s17
private lemma hu_s17_1 :
    u_s17_1.Nodup ∧ (∀ x ∈ u_s17_1, x < 66) ∧
      ((false || Nat.ble (1 + 1) ((66 - 1 - 1) % 3)) = true ∨
        ∀ x ∈ u_s17_1, 66 - 1 - x ∈ u_s17_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s17 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s17_1 : CoverCert :=
  .b 15 0x18ca539ce73a1094ad6b635ae73dee739ad5ad494a50841cc729463 [.b 15
    0xe43a8e9425885b5ed7b9ef73daf6ad0c49d2849c88 [.l 31
    0xa8c1f46d6f5eef56ff73fedf12bbe338b22c, .l 31 0x20d7c2109da93ddb16d5edab5a14ad62e835ef,
    .l 31 0xf645d86d3f7d7f5feffd6efef5ada6f8c5ae, .b 15
    0x731d2852587639ef73dcf6bd8a5210742068 [.i, .i, .l 15
    0xe741d4862d2a7b58c53dab5256741ce7, .l 15 0x73a1873a18e7bdef7bd6f6a16741ce8, .l 31
    0x20f942119d3feffef4fde95b5230b41cf, .l 31 0x394d8baf5dce79b7f78eeeb89da518bdb0, .i, .l
    15 0xe431d0c3a18a6bd8f5b54a4256841906, .l 15 0x1052a1696256e5b98b63d894212a41ca8, .i,
    .i] (.i)] (.i), .b 15 0x31d0839967631ab4b5ca6b9ef6a92c5a52c5a4a9318e8 [.l 15
    0x1ce64a90a4ad684ad8d6b1c85b1084a50848cc7, .l 31
    0x326e6be908c738c7718e6755b5dd5a4a905356f, .l 31
    0x22baae768df95df7f3f7fd7ae2b58e6cf82d6e, .b 15 0xa63a8cb3b18b535cf73ded5b14a62d0349508
    [.i, .i, .i, .i, .i, .i, .i, .i, .i, .l 31 0x1af8d577f5ef4e6f9ffea17be6b2a2615, .i]
    (.i), .l 15 0x190831d0b4b18c635ad7b1697adc9624ea518e6, .l 31
    0x2e0e7b9af9cf359f339e73b8bf6d7c466f8b18d, .i] (.i), .b 15
    0x88629d284a52c4adae7bded7b1ab6b16851ce639cc4 [.l 31
    0xd73651c56dfd6bfeffbfea63b6a4670645eb, .b 15 0x6949ceb4356e3a9af7bded7b5eb5a52842504
    [.l 31 0x114ab67d766dfae7f9fe3b6fd6f464a4c, .l 31 0x22727da4f94addcfffb76b2fad6737660e,
    .i, .i, .i, .l 15 0x10e73952b430eb631cc4a9ae428e849905, .i, .i, .l 31
    0x26b07c21aaf276efb71de715b4aee8462f, .i, .i] (.i), .b 15
    0x54110b41d4a5b9ef7bdeb6bd8d430e83a0e6 [.i, .i, .l 15
    0x25074250a5a9496bdac6292c4ad2a398c7, .l 31 0x1d77c74f872d9af37fc7fbbeeef0bc5f1, .l 31
    0x793f0f7d9ffffffdf7bf8fe8ea7c610, .l 15 0xc6421066298b7b5cd6b1e95ad6751ce6, .i, .l 31
    0x2ad17d611cd698dfbdbee3388d9d372d6e, .i, .i, .i] (.i), .b 15
    0xa74194a5296a529ef731ec731ec5b16761d25 [.l 31 0x1b3746329d238bff9ff6799c5e5a75a4f, .i,
    .i, .i, .i, .i, .i, .b 15 0x873292b52d6a7b9ef6396f5ad6b39d46 [.c 1, .i, .i, .l 31
    0x35ed73e74a6bbdc5737d47118c1d0, .i, .i, .l 31 0x360d8c6b8bcb98bfeb3b5a528ca50, .i, .i]
    (.i), .i, .i] (.i), .l 15 0xe53a1085198b535ce6b9cc639684a5063a4e8, .l 15
    0x18673a1294258a4316d6b18a5ad2951d2932107, .l 15
    0x192749d2b41d895298d631a952da85a8a83a504] (.i)] (.i)
private lemma ref_s17_1 : OddCoverRefuted ps_17_66_1 u_s17_1 16 := by
  rw [ps_eq_17_66_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s17_1
    (rfl : verifyCert 7 cert_s17_1 66 ps_17_66_1 u_s17_1
      16 false 0 [] = true)
private def cert_s17_sk : CoverCert :=
  .l 31 (Nat.add 0x4e96adf14a5af69de78aded6bd2dac5b19b5ed6be2b5a52b39c64f7bdef62148 (Nat.mul
    0x10c5a96c63e119ca92a (Nat.pow 65536 16)))
private lemma ref_s17_sk : OddCoverRefuted ps_17_66_1 u_s17 17 := by
  rw [ps_eq_17_66_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s17
    (rfl : verifyCert 3 cert_s17_sk 66 ps_17_66_1 u_s17
      17 false 0 [] = true)
private lemma ref_s17 : OddCoverRefuted ps_17_66_0 u_s17 17 := by
  refine oddCoverRefuted_of_branch (L := 66) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s17.1 hu_s17.2.1 hu_s17.2.2 ?_ ref_s17_sk
  intro rn hrn
  rw [show activeRes 66 3 false u_s17 3 =
    [(0, true), (1, false)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s17_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s17_1
  exact absurd hrn List.not_mem_nil
private lemma refuted_17_66 :
    OddCoverRefuted (primeSpecsFrom 66 0) (List.range 66) 17 :=
  ps_eq_17_66_0 ▸ ref_s17

/-! ### Odd Covering Refutation for `k = 18`, `L = 76` -/
private def ps_18_76_1 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, false, Nat.sub (Nat.pow 8192 23) 1, 0, 2),
   (29, false, Nat.sub (Nat.pow 8192 29) 1, 0, 2),
   (31, false, Nat.sub (Nat.pow 8192 31) 1, 0, 2),
   (37, false, Nat.sub (Nat.pow 8192 37) 1, 0, 3),
   (41, true, Nat.pow 8192 41, Nat.pow 8192 35, 3),
   (43, true, Nat.pow 8192 43, Nat.pow 8192 33, 3),
   (47, true, Nat.pow 8192 47, Nat.pow 8192 29, 2),
   (53, true, Nat.pow 8192 53, Nat.pow 8192 23, 2),
   (59, true, Nat.pow 8192 59, Nat.pow 8192 17, 2),
   (61, true, Nat.pow 8192 61, Nat.pow 8192 15, 1),
   (67, true, Nat.pow 8192 67, Nat.pow 8192 9, 1),
   (71, true, Nat.pow 8192 71, Nat.pow 8192 5, 1),
   (73, true, Nat.pow 8192 73, Nat.pow 8192 3, 1)]
private def ps_18_76_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1) :: ps_18_76_1
private lemma ps_eq_18_76_0 : ps_18_76_0 = primeSpecsFrom 76 0 := rfl
private lemma ps_eq_18_76_1 : ps_18_76_1 = primeSpecsFrom 76 1 := rfl
private def u_s18 : List ℕ := List.range 76
private lemma hu_s18 :
    u_s18.Nodup ∧ (∀ x ∈ u_s18, x < 76) ∧
      ((false : Bool) = true ∨ ∀ x ∈ u_s18, 76 - 1 - x ∈ u_s18) :=
  nodup_lt_sym_range 76
private def u_s18_0 : List ℕ := filterNotResU 3 0 u_s18
private lemma hu_s18_0 :
    u_s18_0.Nodup ∧ (∀ x ∈ u_s18_0, x < 76) ∧
      ((false || Nat.ble (0 + 1) ((76 - 1 - 0) % 3)) = true ∨
        ∀ x ∈ u_s18_0, 76 - 1 - x ∈ u_s18_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s18 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s18_0 : CoverCert :=
  .b 15 0xa4290c5398e7421495294b62dac731ce6358d5314a5292a420e831ca629484 [.b 15
    0x31508219285196b531ad72dcf7b96e7358a62cca424c541ca6 [.l 15
    0x18e9420e9420ea4298c62d8d4ad6d425654a909314e6, .b 15
    0x7320cb42d4d6b58e73d6f6358e5ad2a4292831ce5 [.i, .i, .i, .i, .l 31
    0xf73df79579cee7ddfd7f8e72f4a4eb0831ea, .i, .i, .i, .i, .i] (.i), .b 15
    0xa5418e74216969d8d7b9ae735ef6296b31d68224e8 [.i, .i, .i, .i, .i, .i, .i, .i, .b 15
    0x639907425686358f735ec7bda9598eb428e9 [.i, .i, .i, .i, .b 15
    0x7298e73a56c735ec7a9ef525475a148 [.i, .i, .i, .i, .l 31 0x1ad5b9f1a5f1fc72bffca96942b1,
    .i, .i] (.i), .i, .l 15 0xc6320e84a98a5354b531ed4252751d28, .i, .i, .i, .i] (.i), .i,
    .i] (.i), .i] (.i), .b 15 0x308a8420e75a14c6b16c72daf7bdcc531695316a3a4e6394e2 [.l 31
    0x1e4a322ead5f4e539efcb1cfdb5ac571ac524f5c5aa, .b 15
    0xa521ce9328eb6316c6b5af7b98c6254c49947418e2 [.i, .i, .l 15
    0xc7421265ad296298a6adcc629c74a908428c5, .b 15 0xa63a108231ab5b1ae63def4b12862145394e2
    [.i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .i] (.i), .l 31
    0x14c642b094a769eafcceef89de149c655749cf, .i, .i, .l 15
    0xc44992e3a14a4adce639cb4a94b4212841ce7, .i, .i, .i] (.i), .b 15
    0xc1325274ad4d7b9ad7b5af7394e7312c49d0929869 [.i, .i, .i, .i, .i, .i, .i, .l 31
    0xf75e10cdbbfe639ed779beeb15d49efab8f5, .i, .i, .l 31
    0x259084215846789e25cb6ad6c5af3942366c58f] (.i), .l 15
    0xa541cc83a5496b12e6b1cd7b18e5a5894a10631525, .l 31
    0x15294246ae27bcce3ec57fccd6b98d335755f69316b, .l 31
    0x416e632506d254bd258beaf7dd679ac6b57cde97b5b0, .l 31
    0x29ca939cea4a56ae2fcd5f9ae5ef985a71a41b063147] (.i), .b 15
    0x318a63a4e96292a5ad4c6b9ed731ee5b18d5a5883a50928cc5 [.l 15
    0xc6499464b12862d6c7bd8d6b56c6a8ec42907218c8, .b 15
    0x7394e84318b4316c5bdae53dee5bd48628e932848 [.i, .l 31
    0x24d83e93b6293d72d6f6f17a5791d4634650f0, .l 15 0x841509631496318f6bdee6adea3b1473a847,
    .i, .i, .i, .i, .i, .i, .i, .i] (.i), .l 15
    0x18c7394e95252752d6d62d4b6ad8a5292a31ce8318c6, .l 31
    0x31d04c25094e33dd6bcd6efacd299b3e92ac5ef735e5, .l 31
    0x1697d252862ee9d294e77fbd7a74be653d9e139c52b, .l 15
    0x105318e85216a6318d6b9cb6b16c62d283a107414a6, .b 15
    0x24662a1264ad0c6392c6bd6d7b58e7356b49929384c6 [.i, .i, .i, .i, .i, .l 31
    0x26674a0e96677b7339fdfbac73fcb6192c35cb, .i, .i, .i, .i, .i] (.i)] (.i)] (.i)
private lemma ref_s18_0 : OddCoverRefuted ps_18_76_1 u_s18_0 17 := by
  rw [ps_eq_18_76_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s18_0
    (rfl : verifyCert 8 cert_s18_0 76 ps_18_76_1 u_s18_0
      17 false 0 [] = true)
private def u_s18_1 : List ℕ := filterNotResU 3 1 u_s18
private lemma hu_s18_1 :
    u_s18_1.Nodup ∧ (∀ x ∈ u_s18_1, x < 76) ∧
      ((false || Nat.ble (1 + 1) ((76 - 1 - 1) % 3)) = true ∨
        ∀ x ∈ u_s18_1, 76 - 1 - x ∈ u_s18_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s18 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s18_1 : CoverCert :=
  .b 15 0x1085218a731ce8421294a94c5318d5b5ad6318b5ad4b4a52941ce7318c529483 [.b 15
    0x21ca731d285318b4b1896b9ef7b18e62d8d6290a39d0739045 [.l 15
    0x10c62a0c84a14b4318c735ab6b96b5a929498e7494c4, .l 15
    0x20e74910a42d485352a7358a5310a6a90a3212631ca7, .l 31
    0x16a646afa3a98a4734be79fa63b3a6773c4d3583e26, .l 31
    0x154531b08ca9a9d398cff3cceb91be6539ba4d7450a, .l 31
    0x2676aa9374f52cfbb3dfbfadfb9aef795c4db29300c, .b 15
    0x672a0ea3298942d8c73ded6318a6316751927390a5 [.i, .i, .i, .l 15
    0xe7399084256a5256d731cd5296b41dc839ca6, .i, .i, .l 15
    0x10749d494a5485a98b7b1ab6a96a4a4ea398a5, .b 15 0x4729caa4b129625ef7b1ad62d6d5910849cc5
    [.l 15 0x482a5696a98a73deb735cd62d28518a6, .i, .i, .i, .i, .i, .i, .i, .i, .i, .l 15
    0x112832d294354b6318a529aa5298b418c5] (.i), .l 31
    0x18b9c1f094dbabdf5db6ed8ae675b61d3841cc, .i, .i] (.i), .l 15
    0xa7414e84b18b531ad5bdcc4bdce53947528e832847] (.i), .b 15
    0x529ce53252a3a1896358d5b5ce6b1ce6316b5254a520a8398c6 [.i, .i, .l 31
    0x1ca7a2afbcf1ba5bb8f5ff3debb6bd2d1a526f83d6b, .l 31
    0x25b2639d09e25b766d8beb9bb7ff6b4ef0952079b1ee, .b 15
    0x210819d683a56b639ec7b9ad7a98961d6941ce739863 [.i, .i, .l 31
    0x2308bed1662b8e7edfe6bf6d5a16abdee6b9c9, .i, .i, .i, .i, .i, .i, .i, .i] (.i), .l 15
    0xa73150951d0852dad631ca7bdcc731ac5a566418e4, .i] (.i), .b 15
    0x61950741d0b429ab62dae635ef7b5ab6314a5ad4949ce731c63 [.l 31
    0x2deb8b5ee9be96c631cd63daee3378deb3a41906b586, .l 15
    0x1c4a324ea51d2e539ef4b1cf5b1ac5b18c520e541ca0, .b 15
    0x14e4319465a14b4a96c5b5ef6b16b5256b3acc931887 [.i, .i, .i, .i, .l 31
    0x260e83e0abdeb5b629bfffd3bd295ad95073970, .i, .i, .i, .i, .i, .i] (.i), .b 15
    0x18264a0c95a9ad6b1ae631ed6a9ae5a5aa3a52631122 [.l 31
    0x25907ba338ca5695e5acef16cdad49be377458e, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x1cdbc1fab737dc6fd9ff37cd5ebb9c235726c4, .l 15
    0x1ce6419295250c5adaa7314c5ad4742148420c3, .i] (.i), .l 15
    0x18a7319074a94b5a5cc5b9ae6316a5a9483a0e5324a6, .l 15
    0x19074248a4a96c4a9cb43dac52d894b14949d4831ce5, .l 15
    0x394e7321084a52c4a18a5b18e529a94a96851c8931d22] (.i), .b 15
    0x7298c749d2d5252c5a9ae6bdae6b9ab635ab4b50842126218c5 [.b 15
    0x24662a1264ad0c6392c6bd6d7b58e7356b49929384c6 [.i, .i, .i, .i, .i, .i, .l 31
    0x26674a0e96677b7339fdfbac73fcb6192c35cb, .i, .i, .i, .i] (.i), .l 31
    0x31b27d170bbe59ad31ff5b59de2d5b3f0ea51ca7adec, .l 15
    0xe631d296294962d8c7b5cb7b58b72d2c4a50848ce5, .i, .i, .l 31
    0x2d4f94630c49f2b5259e6b39eced4c56193be5392d8e, .l 15
    0x24a831cca4314c6316e6394d629ac4a90739d27314c6] (.i), .b 15
    0x5310893a0e85a14d6316d7ad8e7bdad5ad6a52d8a424e7318e3 [.l 31
    0x35c66524c956fbff31bfeadfd6e9ebe2789b2325b112, .l 31
    0x35498c2308ca55cdaface79acef57cd6b48be0e7a9c9, .l 31
    0x353094a2abca36aca7bcd3f9d4ef69c6d68ce1392dac, .i, .i, .b 15
    0xe251927528ea729ce7a58e7ad8c62d8c625282a0e5 [.i, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x1c4a39d493a7ba6bbfcf3b6d62b9d6291645eb, .l 15
    0x208932d095a16a5ad6a72d2d6294a4a92949ce6, .i] (.i), .l 15
    0x20c621d0a3acca62d4d6358f7ad6b5a12b49947498c1] (.i)] (.i)
private lemma ref_s18_1 : OddCoverRefuted ps_18_76_1 u_s18_1 17 := by
  rw [ps_eq_18_76_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s18_1
    (rfl : verifyCert 7 cert_s18_1 76 ps_18_76_1 u_s18_1
      17 true 0 [] = true)
private def cert_s18_sk : CoverCert :=
  .l 31 (Nat.add 0x5297bce98be2d5b56d8ae6f9be2f6ce2f7b5af3a5292a4630841ef7396b52d08 (Nat.mul
    0x3a54b631cd741ce7c2329ce96ada55b (Nat.pow 65536 16)))
private lemma ref_s18_sk : OddCoverRefuted ps_18_76_1 u_s18 18 := by
  rw [ps_eq_18_76_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s18
    (rfl : verifyCert 3 cert_s18_sk 76 ps_18_76_1 u_s18
      18 false 0 [] = true)
private lemma ref_s18 : OddCoverRefuted ps_18_76_0 u_s18 18 := by
  refine oddCoverRefuted_of_branch (L := 76) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s18.1 hu_s18.2.1 hu_s18.2.2 ?_ ref_s18_sk
  intro rn hrn
  rw [show activeRes 76 3 false u_s18 3 =
    [(0, false), (1, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s18_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s18_1
  exact absurd hrn List.not_mem_nil
private lemma refuted_18_76 :
    OddCoverRefuted (primeSpecsFrom 76 0) (List.range 76) 18 :=
  ps_eq_18_76_0 ▸ ref_s18

/-! ### Odd Covering Refutation for `k = 19`, `L = 87` -/
private def ps_19_87_1 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
   (13, false, Nat.sub (Nat.pow 8192 13) 1, 0, 1),
   (17, false, Nat.sub (Nat.pow 8192 17) 1, 0, 2),
   (19, false, Nat.sub (Nat.pow 8192 19) 1, 0, 2),
   (23, false, Nat.sub (Nat.pow 8192 23) 1, 0, 2),
   (29, false, Nat.sub (Nat.pow 8192 29) 1, 0, 2),
   (31, false, Nat.sub (Nat.pow 8192 31) 1, 0, 2),
   (37, false, Nat.sub (Nat.pow 8192 37) 1, 0, 3),
   (41, false, Nat.sub (Nat.pow 8192 41) 1, 0, 3),
   (43, false, Nat.sub (Nat.pow 8192 43) 1, 0, 3),
   (47, true, Nat.pow 8192 47, Nat.pow 8192 40, 3),
   (53, true, Nat.pow 8192 53, Nat.pow 8192 34, 3),
   (59, true, Nat.pow 8192 59, Nat.pow 8192 28, 2),
   (61, true, Nat.pow 8192 61, Nat.pow 8192 26, 2),
   (67, true, Nat.pow 8192 67, Nat.pow 8192 20, 2),
   (71, true, Nat.pow 8192 71, Nat.pow 8192 16, 1),
   (73, true, Nat.pow 8192 73, Nat.pow 8192 14, 1),
   (79, true, Nat.pow 8192 79, Nat.pow 8192 8, 1),
   (83, true, Nat.pow 8192 83, Nat.pow 8192 4, 1)]
private def ps_19_87_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1) :: ps_19_87_1
private lemma ps_eq_19_87_0 : ps_19_87_0 = primeSpecsFrom 87 0 := rfl
private lemma ps_eq_19_87_1 : ps_19_87_1 = primeSpecsFrom 87 1 := rfl
private def u_s19 : List ℕ := List.range 87
private lemma hu_s19 :
    u_s19.Nodup ∧ (∀ x ∈ u_s19, x < 87) ∧
      ((false : Bool) = true ∨ ∀ x ∈ u_s19, 87 - 1 - x ∈ u_s19) :=
  nodup_lt_sym_range 87
private def u_s19_0 : List ℕ := filterNotResU 3 0 u_s19
private lemma hu_s19_0 :
    u_s19_0.Nodup ∧ (∀ x ∈ u_s19_0, x < 87) ∧
      ((false || Nat.ble (0 + 1) ((87 - 1 - 0) % 3)) = true ∨
        ∀ x ∈ u_s19_0, 87 - 1 - x ∈ u_s19_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s19 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s19_0 : CoverCert :=
  .b 15 (Nat.add 0x1506419284a1295296a62d6d6b5ad6358c5ad6a52929424e93a0c729c8619444 (Nat.mul
    0x6328ca43 (Nat.pow 65536 16))) [.b 15
    0xa51110639d284212a5a16c5b5ad6b1cd5ad4c62d29528e73a4c331886 [.l 15
    0x318c6318e93a1084a12a5258c6a98c4a98a52526420c729cc7, .l 31
    0x45ce545b264a139debadeab7c72f9bcf189ce2d839ab631cc, .b 15
    0xe1490c749ce64a98b721ae7b1ae6a9ee6294b2a168018c8 [.i, .l 31
    0x1888b20f95613a4ef9beed4df272b5a54a45ad7396c, .i, .i, .i, .l 15
    0xc72a0e849d095a9ac63dae6316b61d4b31d07294c7, .i, .l 15
    0xc4321084a1285a1ac5b1c87a98b52968594e731cc7, .b 15
    0x70a8a751ce652d8a739cf5bdab7b9aa5190b49ca8 [.i, .i, .i, .i, .b 15
    0x3a46851ce54adaf73dee6a9ef62d48628e8 [.i, .i, .i, .i, .l 31
    0xb63a388d275c57ffe6a74e61d265910, .l 15 0xec41d485214b52def7a98b6216579cc6, .l 31
    0x11a9dd6732d5d6f1ffeadffe6f586290, .i, .i] (.i), .i, .i, .l 15
    0xe741d07424e942d4b5b54a5294c3a50749d07, .l 15 0x86419074a50a4b54b6bdac6ad855250739d06,
    .i, .i, .i, .l 15 0xc631ce641d485294c63d6a5a9874a0e93a4e8] (.i), .l 31
    0x38d26c1f39beb38c694bda9aad654a4ed17c22f7458e, .i] (.i), .l 31
    0x81da47428fbba9695b14b63ffbe6d6bcaf57e5f58b94f4bda8, .b 15
    0x10823a8e74212a52d4b6ad4e62d6f5b96c4216b418e90a0c7 [.l 31
    0x5298f7426e8c292ad2f895f56c4336a4e327cdf163170, .l 15
    0x18c7318e74252a5212d62d8b62d4a4a8ea3a126398c5, .i, .i, .i, .b 15
    0x8342ce74ad4a6a96f53d8c7a9cc69d0a5a12a120c6 [.l 15
    0x1d07399084250b42dec5a98b52d2939d0831ce6, .i, .i, .i, .l 31
    0x356c739d274214b6b58adb12a5a0f7d1b27ae0e, .c 2, .i, .i, .b 15
    0x342ce95a92c5adef6b1ef639085b10a5a0c7 [.i, .i, .i, .i, .i, .i, .l 31
    0x1d58c3129eaf5ff6b5fdbce96dd1d4d8f, .i, .i, .i, .i] (.i), .i, .i, .i, .i] (.i), .i, .l
    31 0x316a7ba338d293dd2b68e616bdab4a59f18b26d7bd90, .l 15
    0x1c6542106525095212a6adab5b14b5a4e95a10739cc6, .i, .i] (.i), .l 31
    0x73150741af6ce55b3eb6a6f17af736b56b17c9b06c191739ea, .l 15
    0x390e7418884a52a5256b4b5ad4a96a52d694a50839cc6398e7] (.i), .b 15
    0x67298c7414c94a4e95a58c6b16c6318b6358c529084a527220e639903 [.l 31
    0x222a8362a94ad2b5a75d5f57dd6d8bbb3694e13949ee7398b, .l 31
    0x3d4d6c5ab746d4b5e1bcf2fddf2befeef89ba758164e839e3, .l 15
    0x8e741d03425474ad6d7b94d6b96e6350b5a568398e8318c8, .l 31
    0x35cd735d28d2318db2fbead5ee758dd695bcab29aa2c82e09, .l 15
    0x298c631cea425474ad6d5ad4d6adab5a14a4254931ce8418c6, .c 2, .l 31
    0x62d9183a0d8c64faca17b76bbd5af7d5ab26d250a39ec7416a] (.i), .b 15
    0xc43184649ce7529295b18a5ad8e6b5cd72d8b4ad6941d2939cc8208a4 [.l 31
    0x4b6097b1f1a4310a5a97a5f37f7f17a5ed1bd1d58520f1b4ef, .b 15
    0x1063852b4196a531cf535ce63dce4394c524c73a4e622027 [.i, .i, .b 15
    0x831d2b4194a639ea6b98f739cb62d2639d2722427 [.i, .l 31
    0x1ee745ef9dd77c6f3be6ef4dd271a4df16b969, .l 15 0xe73a4e8421a84a5496ad2b5a528518e73a107,
    .i, .i, .b 15 0x41d4b4296b7bd4c73dee7316929cea38d27 [.i, .i, .i, .l 31
    0x11a6635c6bffbebffceb76ab5d679ed1, .l 15 0xc6438aa4318c539ef5a96a4290a3a187, .l 31
    0x124d5d1667f396b5ffd3369cdf8835a9, .i, .i, .i] (.i), .i, .i, .i, .i, .i, .i, .i] (.i),
    .i, .i, .l 31 0x1cf526116b2f37daf8bdbdafe31ba62917524f7b1cb, .i, .i, .i, .i, .i] (.i),
    .l 15 0x18c629ce841d2a42d6a5b16e6b16c6354c4ace831cc829ce6, .l 15
    0x31ce6419272a12952d486ad4d5ad0a525093a5074a0c739cc5, .l 31
    0x83d3073def7c2339deb3a5eb6c6733b5633942108b9f26c0ed, .l 15
    0x299073992741d0942d4b5b5aa5b1a9630ea625263a0e7318c7, .b 15
    0x18a80a907429684b56e5bd6c63d4b6ad4c52948418e930844 [.i, .i, .l 15
    0x1ca73a1285a52a52d4c62daa6a9294a909518e839467, .l 15
    0x1ce741d26524ea5294a6310c4ad4b6a52a3a4e7318c6, .i, .b 15
    0xc640d494ad484358e53dac7a9eb5316a5a4e751c84 [.i, .b 15
    0x632169431683b98f7b18f7ad6c4a5683ace3 [.i, .i, .i, .i, .i, .i, .i, .l 31
    0x1eda6a4ed45ddaff14e7eb7d52988c68b, .i, .i, .i] (.i), .i, .i, .c 2, .l 15
    0x1ce5421093a10b4218b5b1ac62509324e731c85, .i, .l 15
    0x14e5395094a4ea42d8c5b54a4ad4a321273a086, .i, .l 31
    0x39d08bdcf6ce939d695b5f758de318bded73a10, .i, .i, .i] (.i), .l 15
    0x399044a1274290b4214b529686292a5214941d0931ce5, .i, .i, .l 31
    0x39ab7c26f8da1394718b5f35be251a5672a422f8394a, .i] (.i)] (.i), .b 15
    0xc44494c749ce74a9684310c72d8b731cb4b18a5292a4210a390e629cc6 [.l 15
    0x20d08320c73a1494214b52d8b4b94e5b12a52d283a889320e7, .l 15
    0x394e631ce64214a2ad6a62d6a6354b62ce9420e751d2841cc5, .l 15
    0x21cc7394c842529429696b52a5314b6ad0a4a8e6420e8218e6, .c 2, .l 31
    0x63170641ef7d296adb74b6b3bbeef9a5e55a56307b9ed7298a, .l 31
    0x68e6c6be6f7ae79b534eb7b79e6711e76f3ac5f0b508e63e0b, .l 31
    0x66a2108be498ca73a5ad9e6b3ac5e96bda369ca707c18f6b54f] (.i), .b 15
    0x14c7298e43a9084294a5298c4adac72d8c6b12c4216a49ce74a0e649044 [.c 2, .l 31
    0x6bda9835b07be95abb1ba5b54ad77ba5e71945f18c1b073de3, .l 31
    0x635ef7c1d27c2138c318cdb38adeb9b5b0d8d6536be0e73d6c, .l 31
    0x83a0a922d08cb169cf37dd792c5f15bd6529d630735ee838c8, .l 31
    0xf635cf5c1d0acad695ef6a6b5ac7378c5e9494e699c21079d85, .l 31
    0x5be2c8127683a569e79b8635dcef9886296d4990749ec6406b, .l 31
    0x5316e6c1f27c693b4b35cdf56cdf76a6ab3b528d83a09821aa] (.i)] (.i)
private lemma ref_s19_0 : OddCoverRefuted ps_19_87_1 u_s19_0 18 := by
  rw [ps_eq_19_87_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s19_0
    (rfl : verifyCert 8 cert_s19_0 87 ps_19_87_1 u_s19_0
      18 true 0 [] = true)
private def u_s19_1 : List ℕ := filterNotResU 3 1 u_s19
private lemma hu_s19_1 :
    u_s19_1.Nodup ∧ (∀ x ∈ u_s19_1, x < 87) ∧
      ((false || Nat.ble (1 + 1) ((87 - 1 - 1) % 3)) = true ∨
        ∀ x ∈ u_s19_1, 87 - 1 - x ∈ u_s19_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s19 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s19_1 : CoverCert :=
  .b 15 (Nat.add 0x9cc8320ea3a54b4ad6c531ad639ae6b58d5ad8b5a94942127418e7394c420c82 (Nat.mul
    0x64190872 (Nat.pow 65536 16))) [.b 15
    0xc7294e43a4e73a92a5298c52d8c731ac7352c5216a49ce849ce641045 [.l 15
    0x14c639d083a12a5218a5adab6b1ac5356a6292741d05414c6, .l 15
    0x39ca62a5084192a4b1694b58a6ad894b109421283212639ca7, .l 15
    0x1cc539cc74212a4218c5a9ab5adcd52d694a5494a0c841d02, .l 31
    0x635ef7c1d27c2138c318cdb38adeb9b5b0d8d6536be0e73d6c, .b 15
    0x210648d68429aa5a9ac7b1c9635aa6a9295ad083a10742465 [.i, .i, .i, .l 15
    0x1073206b429895a58c72dad6354a4a58b420e83a525, .i, .i, .i, .i, .i, .i, .i] (.i), .b 15
    0x290c72a0c74a50a4294b5b18e63dcc62d494a9474a128390e4 [.i, .i, .i, .i, .i, .i, .l 15
    0x20c731d064a56a4a968629aa62da949d29420e831ca3, .l 15
    0x1907224c85a8eb5254a63d4f7a9ac4a12b59d4b414e5, .l 15
    0x39ce8298e849d094a92d4294b4ad2942128420c83a0c4, .i, .i] (.i), .l 31
    0x420b78e76842b39dfde9e79dc6fdc772bacc9706d20c5cc2f] (.i), .b 15
    0x10e6398e829d2941d2b5318d62d8d6316c6b18a521094a4e541cc629c63 [.l 31
    0x62dd29320e8c6709ca16af29acd6d8ddab47528f939ce74149, .l 15
    0x2a0c7320a94a90b5a96d5b5ae4ad6b3b1895214849cc7398e2, .l 31
    0x7b1ae8b60d8d254bcb18b5b59cdb7bce2b39ca75549d08b4ed, .l 15
    0x11cc83a468524c862dce7a9cd729cc6a56b4ad063190631901, .l 15
    0x318e6320e84210852d0b5ad6d5ad8c6294a52529320e739c86, .l 31
    0xc639ae8326aa45b29ded8bdf399ead87da719c9f1942117320b, .i] (.i), .b 15
    0x8528c89318e95214b5ad4c631ad6b5ae6318a62d6a4292831d2519484 [.b 15
    0xc60a5063a9474b56d5b96d63d6b7314c4b149398e928865 [.l 31
    0x316b9bb12a4eb8b5a78c7352cdef49cef49d20e728e9, .i, .l 31
    0x322d8be6f85e34b5275c6278cd6b494a76ad20d9b12d, .l 31
    0x16c7ca4fcca31adebad5ffae5ad3a5e15ba9f173450, .l 31
    0x18c6c26ba49f5b5ab6d5e5f8ded8dd6369ca2f5b5ac, .l 15
    0x10631d093b0ea4a92d62d4f4ad6c5256c4ac8931d04, .b 15
    0x630d49429274316d53dcc7a9ec5b94d5a4c859c85 [.i, .i, .b 15
    0x31d6942d284358f7358f7b16e4ad683ace3 [.i, .i, .i, .i, .l 31
    0xf6ae74dd296b76dfe7374cf1f09aea6, .i, .b 15 0x73b92651ccf539aa7bd8b729ec42547 [.i, .i,
    .b 15 0xc77a4eb33d4f5bdec5bd4f6212a [.l 31 0x321f75d9fa7fffc5ff7fe5f3, .i, .i, .i] (.i),
    .i, .i, .i, .i] (.i), .i, .l 31 0xfa4ef0bcddeddab6fe2b6b5e586ee48, .i] (.i), .i, .i, .l
    15 0x107421073a1495216b5296b52d0862107328c7, .l 15
    0xe5421094212c4a18b5b5cf628eb328e7398a6, .i, .l 15
    0xc641cc83a4ea52d6d6396b5356a32106428a7, .i, .l 15
    0xe63a0e73a92b4a96b5b5ec530eb4a4e639d08, .i, .i] (.i), .l 15
    0x18e442127428ea4a12b529896ad4a5294a41d0831ce5, .l 15
    0x1905424e941d295252d6352b5b12a52528518c6314a6, .l 15
    0xc4325095212b5292d6b16e5358b5294c4aca631485, .l 31
    0x39ab7c26f8da1394718b5f35be251a5672a422f8394a] (.i), .l 15
    0x31c861950a3a8e95256c52d6f72d6b62d2a49d67520a3390e6, .l 31
    0x6b5ca636127c291c56f5a575ab5718c5ed29420e7be0b9b5ef, .l 15
    0x320a7325065212a52d2c62dad6296c5212b520e731d05394c6] (.i)] (.i)
private lemma ref_s19_1 : OddCoverRefuted ps_19_87_1 u_s19_1 18 := by
  rw [ps_eq_19_87_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s19_1
    (rfl : verifyCert 10 cert_s19_1 87 ps_19_87_1 u_s19_1
      18 false 0 [] = true)
private def cert_s19_sk : CoverCert :=
  .l 15 (Nat.add 0x316b52d4a5ad4b5b16b5b18c5b16b5a96a5292a4a5083a0e83a0c7318c529064 (Nat.mul
    0xc64294a531cc739d073a108425295294a5296b62d8b5 (Nat.pow 65536 16)))
private lemma ref_s19_sk : OddCoverRefuted ps_19_87_1 u_s19 19 := by
  rw [ps_eq_19_87_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s19
    (rfl : verifyCert 3 cert_s19_sk 87 ps_19_87_1 u_s19
      19 false 0 [] = true)
private lemma ref_s19 : OddCoverRefuted ps_19_87_0 u_s19 19 := by
  refine oddCoverRefuted_of_branch (L := 87) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s19.1 hu_s19.2.1 hu_s19.2.2 ?_ ref_s19_sk
  intro rn hrn
  rw [show activeRes 87 3 false u_s19 3 =
    [(0, true), (1, false)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s19_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s19_1
  exact absurd hrn List.not_mem_nil
private lemma refuted_19_87 :
    OddCoverRefuted (primeSpecsFrom 87 0) (List.range 87) 19 :=
  ps_eq_19_87_0 ▸ ref_s19

/-! ### Odd Covering Refutation for `k = 20`, `L = 95` -/
private def ps_20_95_2 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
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
   (53, true, Nat.pow 8192 53, Nat.pow 8192 42, 3),
   (59, true, Nat.pow 8192 59, Nat.pow 8192 36, 3),
   (61, true, Nat.pow 8192 61, Nat.pow 8192 34, 3),
   (67, true, Nat.pow 8192 67, Nat.pow 8192 28, 2),
   (71, true, Nat.pow 8192 71, Nat.pow 8192 24, 2),
   (73, true, Nat.pow 8192 73, Nat.pow 8192 22, 2),
   (79, true, Nat.pow 8192 79, Nat.pow 8192 16, 1),
   (83, true, Nat.pow 8192 83, Nat.pow 8192 12, 1),
   (89, true, Nat.pow 8192 89, Nat.pow 8192 6, 1)]
private def ps_20_95_1 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1) :: ps_20_95_2
private def ps_20_95_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1) :: ps_20_95_1
private lemma ps_eq_20_95_0 : ps_20_95_0 = primeSpecsFrom 95 0 := rfl
private lemma ps_eq_20_95_1 : ps_20_95_1 = primeSpecsFrom 95 1 := rfl
private lemma ps_eq_20_95_2 : ps_20_95_2 = primeSpecsFrom 95 2 := rfl
private def u_s20 : List ℕ := List.range 95
private lemma hu_s20 :
    u_s20.Nodup ∧ (∀ x ∈ u_s20, x < 95) ∧
      ((false : Bool) = true ∨ ∀ x ∈ u_s20, 95 - 1 - x ∈ u_s20) :=
  nodup_lt_sym_range 95
private def u_s20_0 : List ℕ := filterNotResU 3 0 u_s20
private lemma hu_s20_0 :
    u_s20_0.Nodup ∧ (∀ x ∈ u_s20_0, x < 95) ∧
      ((false || Nat.ble (0 + 1) ((95 - 1 - 0) % 3)) = true ∨
        ∀ x ∈ u_s20_0, 95 - 1 - x ∈ u_s20_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s20 (Or.inr (Nat.ble_eq.mp rfl))
private def u_s20_0_0 : List ℕ := filterNotResU 5 0 u_s20_0
private lemma hu_s20_0_0 :
    u_s20_0_0.Nodup ∧ (∀ x ∈ u_s20_0_0, x < 95) ∧
      ((true || Nat.ble (0 + 1) ((95 - 1 - 0) % 5)) = true ∨
        ∀ x ∈ u_s20_0_0, 95 - 1 - x ∈ u_s20_0_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s20_0 (Or.inl rfl)
private def cert_s20_0_0 : CoverCert :=
  .b 15 0x14a6314a6321283a1094ad4b5ad4c739ad6b16a6252b52ce7525073a4a4294a6 [.l 15
    0x318e629ce7420e85ad4b5256b6a52d6256a4290841d05420e721ca3, .l 15
    0x1885420c939d094250752daa5b56a6b56c52569428c73210631906, .b 15
    0x14e6318e649d295256a5b16b62dad69d8c5a94b5212841ce8214a6 [.i, .i, .i, .i, .i, .l 31
    0x29eb6b1ef8ca53aceb8adb17be67ba5237a2df28c1ef6a9c8, .l 15
    0xc6398c83a4e94a54a5a56b629895b14b4a9484a0e8318c5, .i, .b 15
    0x10739cc83292b5258a5bd8b635ad32d695ad474a0a841486 [.i, .i, .i, .i, .l 15
    0x839ce542d2c5a9896bdac6b1aa5216c5210541ca5, .i, .i, .i, .l 15
    0x110639ca8421675214a4b94b6298a5254441cc739cc5, .i, .i, .i, .i] (.i), .i, .i] (.i), .l
    31 0x731727aa4d7de70b4713a5ed7c639ec66d7cced865613abd711c22a, .b 15
    0x14c8314a45a9283a58a6316b73d8d7290d4b16b29d2a41d0a1a0a6 [.i, .l 31
    0x1ed6399294a308c719aceb9d6ad9a57558e1768ca0f7b18e, .i, .l 15
    0x14c731cc741d093a1495258a6216a6ad2951907421062a0a8, .i, .b 15
    0xa649cc7631084ad6c6256e5b1aa6216d50d084a9291a0a6 [.l 31
    0x1d07ce138b652956b485b97bc2178662f83dce6298d, .i, .i, .i, .i, .i, .i, .i, .l 31
    0xa5d5add6e32cdb9aa5ffae5378e58cf952939c92e, .i, .i, .i, .i] (.i), .l 15
    0xa7294e94a8ec3b16b4b56d4b1ca5b5095a509424e72a0c7, .l 15
    0x14e739cc8421294312a6a56c52ceb5a5684a4e841907398a7, .l 15
    0x14e831cc64a5275214a62d6b6a9884a929528c949d28420c7, .i, .i] (.i), .l 15
    0x394c739907420e842d0a5214c6356b4ad8b52d493a0e83208731ce4, .l 31
    0xc5b99082a4e8c9b0a5ab3b4ab7bdb165d292a5a918c64f6bdcc83585] (.i)
private lemma ref_s20_0_0 : OddCoverRefuted ps_20_95_2 u_s20_0_0 18 := by
  rw [ps_eq_20_95_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20_0_0
    (rfl : verifyCert 6 cert_s20_0_0 95 ps_20_95_2 u_s20_0_0
      18 true 0 [] = true)
private def u_s20_0_1 : List ℕ := filterNotResU 5 1 u_s20_0
private lemma hu_s20_0_1 :
    u_s20_0_1.Nodup ∧ (∀ x ∈ u_s20_0_1, x < 95) ∧
      ((true || Nat.ble (1 + 1) ((95 - 1 - 1) % 5)) = true ∨
        ∀ x ∈ u_s20_0_1, 95 - 1 - x ∈ u_s20_0_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s20_0 (Or.inl rfl)
private def cert_s20_0_1 : CoverCert :=
  .b 15 0xa4290a839908420c95292a5a98d6318d6b14a5b16b529493a5282a0a639cc5 [.l 15
    0x18e63952741d085296a5b1695b1ac6a94a5a16a42109320e7318a7, .b 15
    0xa622106420e82a98a5312b7398e7354d5b58b41d0b510c639cc5 [.l 31
    0x1cd7c62f8d172aca55c5799d5f18be276cc2529398e739eb, .l 15
    0xc639906421084a5295ad4d5316b7296c52508420e7318c6, .l 15
    0x8294c849d4852d087b14e7a5cb7296d7216751d27318e6, .b 15
    0x630d0952107225ca42d6c72ded4b58d62d086ad073a0e5 [.l 15
    0x10542107395074296a4a56a4a169621083a50631ce3, .l 15
    0xa33a0e8421086258c431cd5ad6c3292951ca73a0a8, .i, .i, .i, .l 31
    0xd4b5af74270d3ece95f7cbcab3c56d17ce538be0c, .i, .i, .i, .i, .b 15
    0x299095a5071a9cb62dae7b52d6b58b439673a4e4 [.l 15
    0x43192849d4a6256d739a95bd684a1e4420c5, .l 15 0xc8424e7424c95216a6312c531083bd462a507,
    .b 15 0x2a509520e763d6d639ee539ce6ad0c49d47 [.i, .i, .i, .i, .l 15
    0x742ce73a56c431ed5a50a42907698e6, .i, .b 15 0x44a1294198f62daf7a9ee7b96952167 [.i, .i,
    .b 15 0x894290663d8d7bd4f7b9ca4a167 [.l 31 0x8cdd09d2b9dffd3c6a93aae6c, .i, .l 31
    0x7423b8b6f8eff9eff67693e2d, .i] (.i), .i, .i, .l 15 0x18e85a0e7521aa5358a52d2779d07]
    (.i), .i] (.i), .i, .l 15 0x2ad2b39ce553949631c86b58a51dea41929, .i, .i, .i, .i, .i, .i]
    (.i), .i, .i] (.i), .l 15 0xa92a0e83a4e84a90952daa5396a5b16b425285292831907, .l 31
    0x16e639ef7be6c9d656c5b13d5f33a56f09524f835107b9e9, .l 31
    0x1a65c9f29be12a5277b5299b7738a5f58a51f17c18e5b96d, .l 15
    0xc6320c8421455a54c5a9ac635aa4ad6c4a5094250631cc7, .i, .i, .i] (.i), .b 15
    0x20e1414ca421275a92c5298b7316c6316a4b10b4a948320a8418c6 [.i, .i, .i, .i, .i, .i, .l 31
    0x1c2842527d21594ed59627db5ebb952737c6b27b9317352f, .l 15
    0x108120a74a4eb5aceb5294f7a94a4210a5992b3152442068, .l 31
    0x1cd2b5b2942129d2968daf7ceaf9ad2b597233949eb7b56a, .i, .i] (.i), .b 15
    0x6419d0741d084a94a531676b58c6b5ac6a96c5a929494e7418e6 [.b 15
    0x42a106421095292a599ac6358d7354c5ad495150739ce7 [.i, .b 15
    0x219063a10b49d4a6b1cb7bde962dac52d0741cc8 [.i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .l
    31 0xf631f2a4a52a5b1796efea57338e6ae8aa93, .i] (.i), .i, .i, .i, .i, .l 31
    0x18f7c59183e31a46dbb5ad2ccef3a3e527ba2e7b9ab, .i, .l 15
    0xe749cc83912b5214b5adaa6a98852127320c8414e5, .i, .l 15
    0xc6398e848d2a4318c5ad4f4ad6a5a948420e839505, .l 15
    0xc6419072a9085254c5ad8c5a94a4a12842127410e6, .i] (.i), .l 15
    0xc73992541d2a4256b5958a62da952d685254a4190841905, .l 15
    0x5298e64250a5258b6310b4b16b5b14c4a92751d0631c86, .l 31
    0x1a6649ef8c60b9de959ee98c6337c62b3c5a538c60d72dcc, .i, .i, .i, .l 15
    0xa63a0e7421065290a6b52b5ad8c5a9495254939ce7294c5, .i, .i, .i] (.i), .l 15
    0x18c53190731cea4a9485314d62d6d6298c5a129425083a0c849887, .l 15
    0x18e539908220e84214a52d2c7294c5ad2b62d4a41d093a10639ce7, .l 31
    0x4adce7bdd07be3194a33ad9d8be2bac5357ade926ce519b5af6398c] (.i)
private lemma ref_s20_0_1 : OddCoverRefuted ps_20_95_2 u_s20_0_1 18 := by
  rw [ps_eq_20_95_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20_0_1
    (rfl : verifyCert 10 cert_s20_0_1 95 ps_20_95_2 u_s20_0_1
      18 true 0 [] = true)
private def u_s20_0_2 : List ℕ := filterNotResU 5 2 u_s20_0
private lemma hu_s20_0_2 :
    u_s20_0_2.Nodup ∧ (∀ x ∈ u_s20_0_2, x < 95) ∧
      ((true || Nat.ble (2 + 1) ((95 - 1 - 2) % 5)) = true ∨
        ∀ x ∈ u_s20_0_2, 95 - 1 - x ∈ u_s20_0_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s20_0 (Or.inl rfl)
private def cert_s20_0_2 : CoverCert :=
  .b 15 0xc631cc631cc9420e94a54a5316a52d8d6ad8d6258a4294a3210941ce9294c3 [.b 15
    0x10e6298e6421094a16a5a1685b1ac735ac5b14a5a8a94250821c87 [.i, .i, .l 15
    0x14c6418e7425295a9285a96c62d8c6a92a5210841d2741866, .i, .i, .i, .i, .i, .l 31
    0x18a539ee6d255962b6aea1ccf37aceaf996291842506a52c, .b 15
    0x681a103514ab4954b4290b62def6a98b3b14b329062a049 [.i, .l 31
    0x39ce7398e8d23784e71ada94bdad49c5f1a462f6b9a4, .i, .l 15
    0xa22144498ab52d674ad6b7bd6b59d4a5a9652a06a, .i, .i, .i, .i, .i, .i, .i, .i, .i] (.i),
    .l 15 0x10e532105421284a94a519ca5adcb5ad6a4a52849d0741866] (.i), .b 15
    0x1052a9063916a4214952dcd52d8e629cc3b52b624a93a4e632488 [.i, .i, .b 15
    0x7315492a5cb3252a5bde95b16972989631034992922827 [.i, .l 15
    0xe83a8e73a508524ea6ad4d5a90b6254841cc832083, .i, .i, .i, .b 15
    0x4188b4a5cc3a56b7bd4b721eb6b589124cb41168 [.i, .i, .i, .i, .l 15
    0x415894b4e85adef5ada76b5ac524aa4114b, .i, .i, .i, .i, .i, .i] (.i), .i, .i, .i, .i, .l
    31 0xf63a31ad28ea5ab9d6235d4f7395dd9749519294b, .i, .i] (.i), .l 31
    0xb3c22a852347d65ac5ebac7e59e5a9e9de717bdf062d4e, .l 31
    0x18c6b9cf6be2f7ca77cd2d6bea787dab6b5a51841ef8c1ab, .i, .i, .i, .i, .i, .i] (.i), .l 15
    0x190539ca641d075216a425484b5ad5b14a5ad4a528e9424e931ce5, .l 31
    0x2d4e6b98dab5f3742d5c56f3def1bb6194c4ad39c5f09bdcf731cb, .l 15
    0x10e739ca8421284a56c531a85b18a535895a949420e7390e831c86, .l 31
    0x31ae745ee8ca327ce348db1a96759c6b36ade73bbe718b5ef6b1af, .l 31
    0x3dcf83a1175252ae318be73bd735bd6e18b52b3acdf07bdcf82145] (.i)
private lemma ref_s20_0_2 : OddCoverRefuted ps_20_95_2 u_s20_0_2 18 := by
  rw [ps_eq_20_95_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20_0_2
    (rfl : verifyCert 7 cert_s20_0_2 95 ps_20_95_2 u_s20_0_2
      18 true 0 [] = true)
private def u_s20_0_3 : List ℕ := filterNotResU 5 3 u_s20_0
private lemma hu_s20_0_3 :
    u_s20_0_3.Nodup ∧ (∀ x ∈ u_s20_0_3, x < 95) ∧
      ((true || Nat.ble (3 + 1) ((95 - 1 - 3) % 5)) = true ∨
        ∀ x ∈ u_s20_0_3, 95 - 1 - x ∈ u_s20_0_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s20_0 (Or.inl rfl)
private def cert_s20_0_3 : CoverCert :=
  .b 15 0x14a42148651ca949d2952d6a4358e6b58e731e94b16a4a129418eb390c5198a5 [.b 15
    0x18c431149425275298c5a9ad5b1ed4bd0c5ace94292832ca821ca6 [.l 31
    0x29ac6b6327ca6f85716ad797cdefaad6f5752117be504c12c, .i, .i, .i, .l 15
    0xa5321073a1084256a635ac6356b62d4a425494210739887, .i, .i, .i, .b 15
    0xc721d6a3210a531aa5356d7b5ea6b1675a1693ac8819ca4 [.i, .i, .i, .l 15
    0xe63a1054210a525297b18a52d2b424e941ce8398e7, .i, .i, .i, .l 31
    0x25ab73db19c993a5a55ce2d9cca958d2357c5cc5c14b, .i, .i, .i, .l 31
    0x106aed673e75df2b2d67faff7786d9d9a3b5334569, .i] (.i), .i, .l 31
    0x35cc6b22e8ce11a4ed1a5a96a62d5a427493eaf8c9ee73d0e] (.i), .l 31
    0x2d6d6398f73e31abe977db16e62f6be6d6c59f29c2318b64e7bdac, .l 15
    0x394e729cc7415084a94b42d8a635695ad695ad0a4a50742107318c4, .l 15
    0x218c539ce74210852549529495b1aa5ad0b5296941928420a7318c3, .l 15
    0x318e7320c7421084214a5ad8c5318d631685a90a42107498e7398a4, .b 15
    0x14e5311482a94751d6e61de9639ae7356a6356a425286288629905 [.l 31
    0x14c4bcd485e6daae7fbb778eef5ab47babce736eeef5c22b, .l 31
    0x260b92a4f7be6ea4e93a573cad7b79d313abe927ce4d925ea, .l 15
    0x14e53990842509325695356d5316b529493a169320e4394e7, .i, .l 15
    0xa629906421483a94b6ad4e6b5ac5296b4a1683a127394a5, .i, .i, .i, .l 31
    0x25ca7be528beaf95a93ce2ddc6ad8cdacf8e2309456b6356c, .l 15
    0x14e5320e8321095214a62d6a62d6c531694a14941cc731cc5, .l 31
    0x29ee82dd08ca51a5652ddb1ac4f78bced5bb28da4e0d5b9c8] (.i), .l 15
    0x5220e2418ea421275252c5b16c7398c6294a528e942547324a741486] (.i)
private lemma ref_s20_0_3 : OddCoverRefuted ps_20_95_2 u_s20_0_3 18 := by
  rw [ps_eq_20_95_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20_0_3
    (rfl : verifyCert 6 cert_s20_0_3 95 ps_20_95_2 u_s20_0_3
      18 true 0 [] = true)
private def u_s20_0_4 : List ℕ := filterNotResU 5 4 u_s20_0
private lemma hu_s20_0_4 :
    u_s20_0_4.Nodup ∧ (∀ x ∈ u_s20_0_4, x < 95) ∧
      ((true || Nat.ble (4 + 1) ((95 - 1 - 4) % 5)) = true ∨
        ∀ x ∈ u_s20_0_4, 95 - 1 - x ∈ u_s20_0_4) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s20_0 (Or.inl rfl)
private def cert_s20_0_4 : CoverCert :=
  .b 15 0xa631d0741d07421284254a5316b5316b5a96b5a94a4a10941ce839ce739cc4 [.l 15
    0x18c739ce73a8e84a14a5b16b5b16a629694a5094a5094210639ca6, .l 31
    0xce7b9c883a328c676c4f5dad317b537ba62d394a51941517b9c4, .l 15
    0x1ca7398e84a10a4a92b4a56b6298d5b16c5ad074a0ea39ce741ca5, .l 15
    0x1ce64210841d495298c5a5ab6b5cb62d8a5292a42508398e731ca4, .b 15
    0x2089398e83a0c952d2d3a9aa5358c5b5ac5a5484a9453990a318e4 [.i, .i, .i, .l 31
    0x41ee7bdf15ce919d633b4af5bdf55852f3952708420f7b1ed, .l 15
    0x18e739ce83a10a5a54a3b12c5298b5b1494a108420e7318a4, .l 31
    0x1e96be0f7be75acb7696f51ee3b5d6774c3ed4945b082d68, .b 15
    0x10149109320685b10d4b92962d4f72d4949d6d5192a318e3 [.b 15
    0x8514ea32448631c9725ab5bdeb5a50c7290b29902 [.i, .i, .i, .l 15
    0xc73a1074214a531ca5214d51d0869d0831905, .i, .l 31
    0x178a2125ceb6def70d635efdf117eeb2c3a44, .i, .i, .i, .i, .i] (.i), .i, .i, .i, .l 15
    0x10c7320c8421485aceb52d4b62ce94a528418e93a504, .i, .i, .i, .l 15
    0xc6320e6419885a0ed5b56962daa524e94250941ce5, .i, .i, .i, .i] (.i), .l 15
    0x1c89320e939d094a509528ee5294c529294a929420a7320e3, .l 15
    0x20a731d08395084a5895a16b5a94c4a14b4a1272a0e7394c3, .i, .l 31
    0x41d06bdf182ad1a62b3cd6b8d565bc56339d2319bdef73de8] (.i), .b 15
    0x10e6329063956a4a169531ad5b1ad529ca4352a524c83a4e73a487 [.l 15
    0x8531d064214b3ad4c6316e5b90c6a14c4a9293a0e7398a7, .l 31
    0x296f5b6118b6108c6d5bdaf8bde997cab2ac9f173a0e741ad, .l 15
    0x18e541ce741d4a4a56a4318b629895a529425293a0e641ce6, .i, .i, .i, .l 15
    0x10e741ce74a10a525096312a62d6a6252b4216641d0841cc7, .i, .l 15
    0x18c63a0a839d28429285b54a52d47525895212641ce739c86, .l 15
    0xce83a4c8425285252a5314a53909625294a528320c739c88, .b 15
    0x8731929329ab3a54b5bdeb63149725895ad034992822428 [.i, .i, .b 15
    0x34988c429cc3a56b7bd6b6a1a96b168124ca41168 [.i, .i, .i, .l 15
    0x2499894b0e95adef6b1a7639ac524c94112b, .i, .l 15
    0xa8399083352a435ca4294f625293a4c8398e4, .i, .i, .i, .i, .i] (.i), .i, .i, .i, .i, .l 15
    0xc832529521285a54c5312b6258742ceb3a0a7390c6, .i, .i, .i, .l 15
    0x11093a0c8421294a4ca6316b5a90b5252841cc8320c3, .i] (.i)] (.i), .l 31
    0x258f6b9cc7be3385655a5316c5b9addf74be6f59caaf94610939cd] (.i)
private lemma ref_s20_0_4 : OddCoverRefuted ps_20_95_2 u_s20_0_4 18 := by
  rw [ps_eq_20_95_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20_0_4
    (rfl : verifyCert 7 cert_s20_0_4 95 ps_20_95_2 u_s20_0_4
      18 true 0 [] = true)
private def cert_s20_0_sk : CoverCert :=
  .c 2
private lemma ref_s20_0_sk : OddCoverRefuted ps_20_95_2 u_s20_0 19 := by
  rw [ps_eq_20_95_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20_0
    (rfl : verifyCert 3 cert_s20_0_sk 95 ps_20_95_2 u_s20_0
      19 true 0 [] = true)
private lemma ref_s20_0 : OddCoverRefuted ps_20_95_1 u_s20_0 19 := by
  refine oddCoverRefuted_of_branch (L := 95) (symBroken := true)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s20_0.1 hu_s20_0.2.1 hu_s20_0.2.2 ?_ ref_s20_0_sk
  intro rn hrn
  rw [show activeRes 95 5 true u_s20_0 5 =
    [(0, true), (1, true), (2, true), (3, true), (4, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s20_0_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s20_0_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s20_0_2
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s20_0_3
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s20_0_4
  exact absurd hrn List.not_mem_nil
private def u_s20_2 : List ℕ := filterNotResU 3 2 u_s20
private lemma hu_s20_2 :
    u_s20_2.Nodup ∧ (∀ x ∈ u_s20_2, x < 95) ∧
      ((false || Nat.ble (2 + 1) ((95 - 1 - 2) % 3)) = true ∨
        ∀ x ∈ u_s20_2, 95 - 1 - x ∈ u_s20_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s20 (Or.inr (Nat.ble_eq.mp rfl))
private def cert_s20_2 : CoverCert :=
  .b 15 (Nat.add 0x9ce8421294a54a52d6b5b16c6316b5ad6b529294a508420e731cc7298c529083 (Nat.mul
    0x19085294c639ce73 (Nat.pow 65536 16))) [.b 15
    0x18a5290a939d0949cea5ad296a98b635ae6b14b5314b4a5283a128318a531ca5 [.b 15
    0x188822507425272ad6b4b50a7b56f72d6c62d894250a590a5320a5 [.l 15
    0x20a6421064a1084a14b5292c5b16a6294c4a107498e829ce5, .l 15
    0xc6390c84a1484a92872d4d6a5ab6254b699674a546318e5, .b 15
    0xc540928525081a9ab4354d6adec4b1ab62527630e63a4c5 [.i, .i, .i, .i, .i, .i, .i, .i, .i,
    .l 31 0xe54e92ad24e35b99ed3b8fe29addb318732d6d16a, .i, .i, .i] (.i), .i, .i, .i, .l 31
    0x18e6c5b18c68cac679b5b78bef36a5b178ce3184e6c6b1ab, .i, .i, .i, .l 31
    0x358f74a6f9cd919d258ad356cdef5c5292b46329416d73e0c] (.i), .l 31
    0x541e492dd49c6abbda59c5b18ef2f9bdaf4a62358cef06491092d6e, .b 15
    0x18a5221074a1285ad6a531876b5ab6ad8c6296952928498e6398e6 [.i, .l 31
    0x18a6b5ed8c251b4f15cda789e2f69d2569ce30a3ded5bd8f, .i, .i, .i, .i, .i, .i, .i, .i, .b
    15 0xc532106424ea5ad2b599ad7316c7b14c529485150639ce7 [.l 31
    0xa53a2b846bab46b6debb9e7f52d52f98da2a7c1b0, .i, .i, .i, .i, .i, .i, .i, .i, .l 15
    0x18c639cc8495294296b6316d4ad4852148420c739104, .i, .i, .i] (.i)] (.i), .l 31
    0x2a09631f073df5852d1ada9ccdaf9cd357ac6548c630745b08396d, .l 31
    0x4b5ec7324e64a2f8ca52a5a98dd659bda56bda758c62f8c1ed9396d, .l 15
    0x5298e8398e74a0e74a92a4a90c6314c5216952d4a3250741ce729ca3, .l 15
    0x19ce641526421475296b5b589631cb7252b4a968420e839ce729086] (.i), .b 15
    0x10c739ce73a0e8425084a94b5316b5ad8c5ad8c5296a425293a10841ce8318a3 [.b 15
    0x10e63a5063956a4216a5adad5b1ae529ca3b52b524c83a4e63a087 [.i, .b 15
    0x6731949329ab3a52b5bdeb5b149729a95a903499281a428 [.l 31
    0x1a35751ce8c694a5196de317ad636b46308bdcf64188, .i, .i, .i, .b 15
    0x341cab425cb4256b7bd6b6a1c96b168120ca41148 [.i, .i, .i, .i, .l 31
    0x593353a65f1c5bfed5f4ecf357a499382256, .i, .i, .i, .i, .i, .i] (.i), .i, .i, .i, .i, .l
    15 0xc731d08521285a52c52d0b62586428eb41ca7410c6, .i, .i, .i] (.i), .l 15
    0xa531ce73a12a3ad4d6316d6390c6214c4a9293a108318a7, .l 15
    0x14a7318e73a1074a54b62d6c5b12c3a9495292939ce641cc6, .l 31
    0x360c7be108369484af485b18bdb52aca559425164e2e83dce, .l 31
    0x318e7be2d7460f94f15a46b4c62d17da949ca326bdf0645cf, .i, .i, .l 15
    0x10c73a0c649d095252b5b12a72d4a6214c4a56542108398e7, .i, .l 15
    0x14c63a0e731908429095b5495b1275a989421263a1073a087] (.i), .l 31
    0x4aa0c73d8f6c24f9429485ad4b6f39b6a17c5a75955f1841d1641cc, .l 15
    0x294c831ce749d294252b629696316b5ace9525294a12841ce7318e6, .l 15
    0x10e739c874a1284254b535a95b18a5b1a95a949424e7394c739885, .l 15
    0x318c6320e7421094212a3a96d52d8c5ad695212949d0741d08398a7, .l 15
    0x31cc83a1093a52a52d6b4b16c6b56c5b10a5a9694a507398e7414a2, .b 15
    0x3110631d2649d0b5a5a85296b6b5ab7398b5b12962ca83214631c86 [.i, .i, .i, .i, .i, .i, .i,
    .l 31 0x3d2b63def6ce9486691be63bc6ed9c629785ad18ba5172d06, .l 31
    0x34914462b9a5f6abb339d257bd3fdbd2b47eb556ce6c6b910, .i, .i] (.i)] (.i), .b 15 (Nat.add
    0x14c5294a6520c84210a52d8a4b98e6b5ae6b1c95314b521294190a314a5214a5 (Nat.mul 2 (Nat.pow
    65536 16))) [.l 15 0x294c731ce8421085a54a3ad6b6b16a6ad4c5ad0842107398e739cc5, .l 15
    0x5314c721908399295290c529ab62d4a52969525294a4e8398c7320a5, .b 15
    0x310e429527425484a18c621ea63dcc6b54a6316a421284a886298c5 [.i, .i, .i, .i, .i, .i, .i,
    .i, .i, .i, .b 15 0x14a71988a3a92759d4d625ac7b96d5a5ac5a50832d4729cc5 [.i, .i, .i, .i,
    .i, .i, .l 15 0x85390ea3a9475196d6398f6b14a6b56a41d6b39ce5, .i, .i, .i, .i, .i, .i]
    (.i)] (.i), .l 15 0xe42a0e4418ea421275292b52d4c7318b5a968528e94214732487414a6] (.i)]
    (.i)
private lemma ref_s20_2 : OddCoverRefuted ps_20_95_1 u_s20_2 19 := by
  rw [ps_eq_20_95_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20_2
    (rfl : verifyCert 8 cert_s20_2 95 ps_20_95_1 u_s20_2
      19 false 0 [] = true)
private def cert_s20_sk : CoverCert :=
  .l 15 (Nat.add 0xad4b5b16b5ad6c5b18c5b18c5b16b52d4a4a5294250839ce739cc6318a520c42 (Nat.mul
    0x84319485298c631cc739d08421294252a5296b5ad6b5b16c5b16b5 (Nat.pow 65536 16)))
private lemma ref_s20_sk : OddCoverRefuted ps_20_95_1 u_s20 20 := by
  rw [ps_eq_20_95_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s20
    (rfl : verifyCert 3 cert_s20_sk 95 ps_20_95_1 u_s20
      20 false 0 [] = true)
private lemma ref_s20 : OddCoverRefuted ps_20_95_0 u_s20 20 := by
  refine oddCoverRefuted_of_branch (L := 95) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s20.1 hu_s20.2.1 hu_s20.2.2 ?_ ref_s20_sk
  intro rn hrn
  rw [show activeRes 95 3 false u_s20 3 =
    [(0, true), (2, false)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s20_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s20_2
  exact absurd hrn List.not_mem_nil
private lemma refuted_20_95 :
    OddCoverRefuted (primeSpecsFrom 95 0) (List.range 95) 20 :=
  ps_eq_20_95_0 ▸ ref_s20

/-! ### Odd Covering Refutation for `k = 23`, `L = 160` -/
private def ps_23_160_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  [(3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1),
   (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1),
   (7, false, Nat.sub (Nat.pow 8192 7) 1, 0, 1),
   (11, false, Nat.sub (Nat.pow 8192 11) 1, 0, 1),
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
   (59, false, Nat.sub (Nat.pow 8192 59) 1, 0, 4),
   (61, false, Nat.sub (Nat.pow 8192 61) 1, 0, 4),
   (67, false, Nat.sub (Nat.pow 8192 67) 1, 0, 5),
   (71, false, Nat.sub (Nat.pow 8192 71) 1, 0, 5),
   (73, false, Nat.sub (Nat.pow 8192 73) 1, 0, 5),
   (79, false, Nat.sub (Nat.pow 8192 79) 1, 0, 5),
   (83, true, Nat.pow 8192 83, Nat.pow 8192 77, 5),
   (89, true, Nat.pow 8192 89, Nat.pow 8192 71, 5),
   (97, true, Nat.pow 8192 97, Nat.pow 8192 63, 4),
   (101, true, Nat.pow 8192 101, Nat.pow 8192 59, 4),
   (103, true, Nat.pow 8192 103, Nat.pow 8192 57, 4),
   (107, true, Nat.pow 8192 107, Nat.pow 8192 53, 4),
   (109, true, Nat.pow 8192 109, Nat.pow 8192 51, 4),
   (113, true, Nat.pow 8192 113, Nat.pow 8192 47, 3),
   (127, true, Nat.pow 8192 127, Nat.pow 8192 33, 3),
   (131, true, Nat.pow 8192 131, Nat.pow 8192 29, 2),
   (137, true, Nat.pow 8192 137, Nat.pow 8192 23, 2),
   (139, true, Nat.pow 8192 139, Nat.pow 8192 21, 2),
   (149, true, Nat.pow 8192 149, Nat.pow 8192 11, 1),
   (151, true, Nat.pow 8192 151, Nat.pow 8192 9, 1),
   (157, true, Nat.pow 8192 157, Nat.pow 8192 3, 1)]
private def cert_23_160 : CoverCert :=
  .b 15 (Nat.add 0x148421485294a52148421484214641906318c431084310422084200002100000 (Nat.mul
    (Nat.add 0xc6318c6418c6318c6318c641906318c642106319064190841946421064210842 (Nat.mul
    (Nat.add 0x10842208441108421886318c632106318c8320c83210842106318c631904318 (Nat.mul
    0x1080 (Nat.pow 65536 16))) (Nat.pow 65536 16))) (Nat.pow 65536 16))) [.b 15 (Nat.add
    0x294a4a9294a5294250842107420e739cc6398c7318c6294c5294842108418c63 (Nat.mul (Nat.add
    0xc8421085214a6298a631cc6398e739ce741d08421084a5294a50a4a54a5292a5 (Nat.mul 0x4318
    (Nat.pow 65536 16))) (Nat.pow 65536 16))) [.i, .i, .i] (.i), .b 15 (Nat.add
    0x292a4a50a4a52942508425093a0e7398e7318e631cc6298a6214a52108419064 (Nat.mul (Nat.add
    0x8421485294a5318c6318c731ce731ce83a0e8421094252a4a52a4292b4a92a5 (Nat.mul 0x86419
    (Nat.pow 65536 16))) (Nat.pow 65536 16))) [.i, .i, .i, .i, .i] (.i)] (.b 15 (Nat.add
    0xa9294a5284a1283a108420e839ce839cc7318c6294a5290a4210641906210842 (Nat.mul (Nat.add
    0x1294a5294a5294a9094a5294a5284a5294a5494a94a5294a4a92a4a9294a5294 (Nat.mul (Nat.add
    0x621906421085294a5298a6318c6398e739ce739ce73a1084210942508425294a (Nat.mul 0x842210c
    (Nat.pow 65536 16))) (Nat.pow 65536 16))) (Nat.pow 65536 16))) [.i, .i, .i] (.i))
private lemma refuted_23_160 :
    OddCoverRefuted (primeSpecsFrom 160 0) (List.range 160) 23 :=
  oddCoverRefuted_root_of_verifyCert (Nat.ble_eq.mp rfl)
    (rfl : ps_23_160_0 = primeSpecsFrom 160 0)
    (rfl : verifyCert 5 cert_23_160 160 ps_23_160_0 (List.range 160) 23
      false 0 [] = true)

/-- **Moderate-Rank Odd Jacobsthal Upper Bound**: every odd integer $m \ge 1$ with
$\omega(m) = k \in \{3, \dots, 20\}$ satisfies
`jacobsthal m ≤ primorialJacobsthalVal (k + 1) / 2`. -/
theorem jacobsthal_odd_le_moderate {k m : ℕ} (hk3 : 3 ≤ k) (hk20 : k ≤ 20)
    (hm : 1 ≤ m) (hodd : ¬ 2 ∣ m) (hω : ω m = k) :
    jacobsthal m ≤ primorialJacobsthalVal (k + 1) / 2 := by
  match k with
  | 3 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_3_5 hm hodd hω
  | 4 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_4_7 hm hodd hω
  | 5 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_5_11 hm hodd hω
  | 6 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_6_13 hm hodd hω
  | 7 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_7_17 hm hodd hω
  | 8 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_8_20 hm hodd hω
  | 9 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_9_23 hm hodd hω
  | 10 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_10_29 hm hodd hω
  | 11 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_11_33 hm hodd hω
  | 12 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_12_37 hm hodd hω
  | 13 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_13_45 hm hodd hω
  | 14 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_14_50 hm hodd hω
  | 15 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_15_53 hm hodd hω
  | 16 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_16_59 hm hodd hω
  | 17 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_17_66 hm hodd hω
  | 18 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_18_76 hm hodd hω
  | 19 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_19_87 hm hodd hω
  | 20 => exact jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_20_95 hm hodd hω
  | 0 | 1 | 2 => omega
  | _ + 21 => omega

/-- **Odd Rank-23 Jacobsthal Upper Bound**: every odd integer $m \ge 1$ with $\omega(m) = 23$
satisfies `jacobsthal m ≤ 160`. -/
theorem jacobsthal_odd_le_160_of_omega_eq_23 {m : ℕ} (hm : 1 ≤ m) (hodd : ¬ 2 ∣ m)
    (hω : ω m = 23) :
    jacobsthal m ≤ 160 :=
  jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_23_160 hm hodd hω

end Nat
