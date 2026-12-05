module

public import PaperLib.NumberTheory.Jacobsthal.Basic

import PaperLib.NumberTheory.Jacobsthal.CoveringDuality

/-!
# Subcritical-Rank Odd Jacobsthal Covering Bound ($k = 21$, $L = 100$)

This module certifies the reflection-pruned linear-programming dual covering refutation for odd
integers $m \ge 1$ with $\omega(m) = 21$, proving $j(m) \le 100 = h_{22} / 2$.

## Main declarations

- `Nat.jacobsthal_odd_le_100_of_omega_eq_21`: for odd $m \ge 1$ with $\omega(m) = 21$,
  `jacobsthal m ≤ 100`.
-/

@[expose] public section

open scoped ArithmeticFunction.omega

namespace Nat

/-! ### Odd Covering Refutation for `k = 21`, `L = 100` -/
private def ps_21_100_2 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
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
   (53, true, Nat.pow 8192 53, Nat.pow 8192 47, 3),
   (59, true, Nat.pow 8192 59, Nat.pow 8192 41, 3),
   (61, true, Nat.pow 8192 61, Nat.pow 8192 39, 3),
   (67, true, Nat.pow 8192 67, Nat.pow 8192 33, 3),
   (71, true, Nat.pow 8192 71, Nat.pow 8192 29, 2),
   (73, true, Nat.pow 8192 73, Nat.pow 8192 27, 2),
   (79, true, Nat.pow 8192 79, Nat.pow 8192 21, 2),
   (83, true, Nat.pow 8192 83, Nat.pow 8192 17, 2),
   (89, true, Nat.pow 8192 89, Nat.pow 8192 11, 1),
   (97, true, Nat.pow 8192 97, Nat.pow 8192 3, 1)]

private def ps_21_100_1 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (5, false, Nat.sub (Nat.pow 8192 5) 1, 0, 1) :: ps_21_100_2

private def ps_21_100_0 : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  (3, false, Nat.sub (Nat.pow 8192 3) 1, 0, 1) :: ps_21_100_1

private lemma ps_eq_21_100_0 : ps_21_100_0 = primeSpecsFrom 100 0 := rfl

private lemma ps_eq_21_100_1 : ps_21_100_1 = primeSpecsFrom 100 1 := rfl

private lemma ps_eq_21_100_2 : ps_21_100_2 = primeSpecsFrom 100 2 := rfl

private def u_s21 : List ℕ := List.range 100

private lemma hu_s21 :
    u_s21.Nodup ∧ (∀ x ∈ u_s21, x < 100) ∧
      ((false : Bool) = true ∨ ∀ x ∈ u_s21, 100 - 1 - x ∈ u_s21) :=
  nodup_lt_sym_range 100

private def u_s21_0 : List ℕ := filterNotResU 3 0 u_s21

private lemma hu_s21_0 :
    u_s21_0.Nodup ∧ (∀ x ∈ u_s21_0, x < 100) ∧
      ((false || Nat.ble (0 + 1) ((100 - 1 - 0) % 3)) = true ∨
        ∀ x ∈ u_s21_0, 100 - 1 - x ∈ u_s21_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21 (Or.inr (Nat.ble_eq.mp rfl))

private def u_s21_0_0 : List ℕ := filterNotResU 5 0 u_s21_0

private lemma hu_s21_0_0 :
    u_s21_0_0.Nodup ∧ (∀ x ∈ u_s21_0_0, x < 100) ∧
      ((false || Nat.ble (0 + 1) ((100 - 1 - 0) % 5)) = true ∨
        ∀ x ∈ u_s21_0_0, 100 - 1 - x ∈ u_s21_0_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_0 (Or.inr (Nat.ble_eq.mp rfl))

private def cert_s21_0_0 : CoverCert :=
  .b 15 (Nat.add 0x1ce731cc741d2a4250a52d6b5ad4c6b18c6316b5a529528e74a10741ce6310a4 (Nat.mul
    0x43 (Nat.pow 65536 16))) [.l 31
    0x9839d1542509ca92b5efbc5739ddefce5717bdab38c24b845cd5b968, .l 31
    0x105c1eb941f4742348da70b5f56c6ad7cead79c6d18ddef7c26b629ce, .b 15
    0x539ce839d075212a5ad896358b6adab6218b4a94b51d0741d0831865 [.i, .l 31
    0x3b5cf6be30a4e9695e98be39ac6f57d6eb2bd9d284a2e7c949, .i, .i, .i, .l 31
    0xd8aa0d732339ced6c3f1abe336b5ebc9d677a3a30835f45b18b, .l 31
    0x4a9ec831f28ca53b56d6ce77ad4737e66daa5eb0849d0831ab, .l 15
    0x6314c739d264ad4a5294b629ab629675ad4a4a5274190641ca3, .b 15
    0x2a10841cea32d0c5a5a86396b6356b3294853147420a739466 [.i, .l 31
    0x5c9ca745ee7d6f16f1d3d571da5f12ad2b1ab24f63a4d, .i, .l 15
    0x63a0e641d284290b2a149621ab5b9295a9464a0a6418c5, .b 15
    0x1909421074b12d629a773dab6ad8a4a12b49ce5398c3 [.i, .i, .i, .i, .i, .i, .l 15
    0x424e841d265a4eb531694b1ac4ad485250542124, .l 31
    0x8ca4c751efb4ef8be2fbcd7f9ad2719d58f55106, .l 31
    0x8bdab7cabfbcf38b5bb7bdff5bc28f9ca0ea38e6, .l 31
    0x46d68c178fbb199f3fecd3d69d656c69cf4a26a, .i, .l 15
    0x3a5072a0ab4354a525ac59d6b5212b4950641cc4] (.i), .i, .l 15
    0x739cc639d07425293a568625896318c42525420c739905, .l 15
    0x40ce73a149425693314962d6d5ad484292b39ce6420a6, .l 31
    0x12529ed839b184b12c56d6a62f7d66f59d22a9c9b17396b, .i, .l 15
    0x83950739cc83a90a59d6c5a56b6a5284a9264a4c749ce7, .i, .l 15
    0x8418e739d0842549525485a56b5bd68521474a4a742504] (.i), .l 31
    0xd5bdb16c9d4ad275a571abe697ddddbd4eb39ca307be115bd4b, .i] (.i), .b 15
    0xc3418a94992642d6859d294a9ab5adce5a92b6256b2a4e9518c921d24 [.b 15
    0x72906641ce94a4eb51d6a4b98e6396c5396b629284a8e62a0e6 [.i, .i, .i, .i, .l 15
    0x7418e8425285254a42d4962d6a625295250939ce8310e7, .l 31
    0x7b14d8ba109ca935467fae2d9be69bb5ab28511073e0e, .i, .l 15
    0x6394e83a5293a94c4a16a52daa5a5084a4e94a0e8198c7, .i, .i, .i] (.i), .b 15
    0x38523424a919d6b3310b3a16a5bdeb5a5a76b94652ca648d08 [.i, .l 15
    0x31468399075a1293290c529ac6a96d4294b4a90649ce7, .l 31
    0xb745ce92e947d2789bad6c4e4fd5eb5a3a356c66e7b547, .i, .i, .i, .b 15
    0x1d63428a91194c6a1466296f7a969431c94b08750d29 [.i, .i, .i, .i, .i, .l 15
    0x328a7519265256b621684bdc7521e8528a6494e8, .i, .l 15
    0x256342ca93a98d59d8a63dea5a10c5258450929, .i, .l 31
    0x69329b9ec6d6b5cc2cde7271947f9946b09a9f1, .i, .i] (.i), .i, .l 15
    0x6298ca2a5085a52b5a14c531ab51d4a3a5094a10939486, .i, .i, .i, .i] (.i), .l 31
    0xf4c94e7c5ae9ca1394e777f2f8b6af69deb2ac672745f27218e, .c 2, .i, .l 31
    0x1cd5ae3473d928cad58ce75c6637d5e52ae2718cdf07ba705360b, .i, .i, .l 31
    0x20f839b47be2e8d673c3d94ce2739df18b5ab2a42128bdcc72ded, .i, .l 31
    0x1c9641f0749f28d674936b4b5f17c6ab6b5650ad2737c1cf63dcd] (.i), .b 15
    0x341cca318c6529484a16b62d6b6b54a6a4ed4ad4a2a10939ce92a4a7 [.l 31
    0x1917b22b5bdf59567384f1494af986672b4e539423383db15a54e, .l 31
    0x53a2f73dd684a928d31bd56ffddf3b9637596934846107bdee, .l 15
    0x541ca9398e84a50a525ca52d6e52d4a5312a4a4e852529390c9, .l 15
    0x4398e73a0c65254a3a16d5a98d5996a6a948519284a10932088, .l 31
    0x68462d5c2519d29385e98b52fa8575395a53ac5d2842125d130, .b 15
    0x220e651cc85ad0942d6c5ad6d5a1a86a16b589084a0e91a487 [.l 31
    0x741b18be94a3ad4a6717a5b96e2e587e6526ba6d7356b, .l 15
    0x220a831d283ad466ad6a4a98a5b58d4254649d06418c5, .i, .l 15
    0x53a12739908428e95a92b5b54d3ada84a128420a731c89, .l 15
    0x3424e839cea4ad693a98b6316b3b16a4a907320e8314a6, .l 15
    0x3418c849d07324e95ad695258b4b18a42125424e83a4c6, .l 15
    0x4324e74a0e7325075a96d5b16a52d4852d083a50631ca6, .i, .b 15
    0xd0732cc86b528629ab5a9c8725cc5ac68421064a867 [.i, .i, .i, .i, .i, .l 15
    0x152759d4c7a52b5b966629ec5ad66420e93b087, .i, .b 15
    0x92661d0c41d6b7358b69d8d6ad894250543469 [.i, .i, .i, .b 15
    0x28ad3a90662dee6ade763d8d4a9054bc49 [.i, .i, .l 15 0x8428ee41d6a5b5ea43d2a49ce73a8a8,
    .i, .i, .b 15 0x595a74998b7b9ab79dec6a54853c49 [.b 15 0x16459d26529ee53d2f62d695b489 [.l
    31 0xa326793a3afbbcdec27296552, .i, .i, .b 15 0x595684996c7adea7ad6953889 [.i, .l 31
    0x28ea7e348c691fd2318cdd1, .b 15 0x105528a95bd4a7a54a53ca9 [.l 15
    0x228c76ad8d7a94a63888, .l 15 0x5190b3b1cd3b92b4b4e8] (.i), .i, .i, .i, .l 15
    0x1a75314b4354f4b528430a8] (.i), .i] (.i), .i, .l 15 0x942ce76a9ec7ade76310732168, .l 31
    0x2a983577b6773f4bfca631297213, .i, .l 15 0x1275a5277adaf7accc6290642c68] (.i), .i]
    (.i), .i, .l 31 0x4ba1267a2fb5694a52bfd46b8a460c8c150, .i, .i, .i] (.i), .i, .l 31
    0x5454e9c5fb84279dd6b7a7f97a4df56ca4d8452e, .i, .i, .i] (.i), .i, .i, .l 15
    0x4398e83a5264a4eb5290a4b14c4b10b59d473a907398c7, .i] (.i), .l 31
    0x52dd153633be61a7ef78c7f3f97390b7e74a4dd48ce0d5c5d1, .l 31
    0x96360e649f1846d29ded4deb79ade55cdad2acdd2836506b58f, .l 15
    0x739908398e85292a5a4eb62d6b6a9684ad29528e94a1283a0c7, .l 31
    0xc639b1942167cab4be315bd35abc1b6b52b495611942126c5ad, .i] (.i), .l 31
    0x12c72db06b5cfa4271a5a35cd2bacf35b8e759b5ab6852128c9b07b9e7, .l 15
    0xa6320c7419274a8e95ad8a62d8d5b1ac3ad6a529694a52841cc639cc5] (.i)

private lemma ref_s21_0_0 : OddCoverRefuted ps_21_100_2 u_s21_0_0 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_0_0
    (rfl : verifyCert 13 cert_s21_0_0 100 ps_21_100_2 u_s21_0_0
      19 true 0 [] = true)

private def u_s21_0_1 : List ℕ := filterNotResU 5 1 u_s21_0

private lemma hu_s21_0_1 :
    u_s21_0_1.Nodup ∧ (∀ x ∈ u_s21_0_1, x < 100) ∧
      ((false || Nat.ble (1 + 1) ((100 - 1 - 1) % 5)) = true ∨
        ∀ x ∈ u_s21_0_1, 100 - 1 - x ∈ u_s21_0_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_0 (Or.inr (Nat.ble_eq.mp rfl))

private def cert_s21_0_1 : CoverCert :=
  .b 15 (Nat.add 0x18a6314c941ce94a10b52d4a6b1ad6b5cd6b50b5ad6b4a1083a128318a6318a5 (Nat.mul
    0x62 (Nat.pow 65536 16))) [.l 15
    0x529907419084a14852dac6b5ab739ed7acec5a98a3a50939cc731466, .b 15
    0x611c87228e9429283316c4b52b7b58d72d8b62d8841d09594c5298a5 [.b 15
    0x619cc742128524cb52d8d631cc731cb62d8a4a5494a0c7318e6 [.i, .i, .i, .i, .i, .i, .i, .i,
    .i, .i, .l 31 0xc3b9af8d690a49959d6fadefdaedaf6dc6948522d631aa, .i, .i] (.i), .l 31
    0xe2b58c8c64f94e31bd2f6c6298c7355e4e99942907bdec639ac, .l 15
    0x390c631928525285ad6b7b58f729ee6296c6a12752107294a6, .b 15
    0x30ce438d474a5092ad8c52d6f725cb5b18b521074b105398a5 [.l 15
    0x811ce83a50949d495a9cc52dca4a5696250839d07410a4, .l 15
    0x721ca4424ea4214a529cd535ad5ad4a3212a420c6318a7, .l 31
    0xf641cb745af9ca93a4b74b62dbb5233a51d36be6d6ba06, .l 15
    0x622106398e83a4a95b54d5b56a5314a419273a508498e4, .l 15
    0x388a63a4e73a8ca4a5ad6b58d6256a5350851cea31ca3, .l 15
    0x394e5298c84212a6a5c7539af5a96a6294939d29420c5, .l 15
    0x7310c841d084290b4a1a842d8d6214952d09420e6310a6, .l 15
    0x21ce63212b419464b56c4ad8e5ad0c4a8e741d29318e5, .i, .i, .b 15
    0x14872a148429092b18d631ed7296c62968429a831ca6 [.l 15
    0x115254a90959d6d631ef7adcb6396a321c342084, .l 15
    0x5220cb5ad093a8ed5318d6352b52d06435852a0e6, .b 15
    0x20a72ad07420a97a9ad6adee6b5ae6214e49927 [.i, .i, .i, .i, .i, .i, .l 15
    0x394e7528e83a5ab4bdcd5a92c42d07798a6, .i, .b 15 0x418c4620c8429ea7296e7b5af7312a49947
    [.i, .l 15 0x84196a5a4e96290f4ad4b5256b32ce5, .i, .b 15
    0x829c6d421297a9ca7bdad7b98851927 [.l 31 0x51f0bde73bd717edf33c5a758be8a, .b 15
    0xe23b0e73a5eb43dad6bdcb49d48 [.i, .l 15 0x1cc839ce87a98a4bdea42548, .l 15
    0x71509421286a54b53d4a42167, .i] (.i), .l 15 0x2ce95a5295354c735ac5356b528c6, .l 31
    0x6e527da92a57ddb6716c626ea4a0b, .i, .l 15 0x19075312a525ad52d6e5a1673a524, .i] (.i),
    .i, .l 15 0xe63994b5214b4a18b4292b42d0a59ce5, .l 15 0x1473992a62127621cb5294862d0769d25]
    (.i), .i] (.i), .i, .b 15 0x1468238ea62105739c97b5c86bd4b3a16d59127 [.i, .i, .l 31
    0x266be4a7985edfceffad5b76cb297b6db3, .i, .i, .i, .l 15
    0x314e461d0939d8d53d6c5a16b520ea794aa, .l 15 0x54a0eb4a9672316c5358d3a96b3a54c410cb, .i,
    .i, .i] (.i), .i, .i, .i, .i, .i, .i, .i, .i] (.i), .i, .i] (.i), .l 15
    0x729ca722508424e85a54a529ab4b5695b12b421294290829867, .l 31
    0xf33d705c651a4e509dab6d6355d6b739d6928524d7bd7072da6, .l 31
    0xe549c574df59be38ae6f7c5abacfb96b5b35ad2118c1896b10b, .l 15
    0x390c6324ea425456216f5a9cd6b9ab4ad6b41d293a525318a7, .l 31
    0x16a5ad6b8ba72a4e75a5676c5b76e72b7a66759ce339b18a5b92d, .i, .l 31
    0x973a4d945f39c691ade96ae2f6ce6d395eb58d24fac5d48b168] (.i), .b 15
    0xe42a0e3498eb4a1476312d6318c7bdac631a9630ea4256832467414a7 [.i, .i, .i, .i, .i, .i, .l
    31 0x8531c7846728d698adb37c675bd671a9d2b584e718bd2d7356d, .b 15
    0x48d08124a65a4ea530eb5a56f7ad4c61d6b51d2b3152342048 [.i, .i, .i, .i, .i, .i, .i, .i,
    .i, .i, .i, .i, .l 31 0x9a2553cd8abd2b37b736b7ff5b61b0a569553249a4933] (.i), .l 15
    0x7298e721d084a52a5294d631ad6316b6294b4a9094a104318a4, .i, .i] (.i), .b 15
    0x6318c72a5484a5295b18b535a9739ab6a58c5a9484a50851885314a6 [.b 15
    0x314e63a1464252c6350c6a1ee6b16b72d0b3a148494a5310a7 [.i, .b 15
    0x14c6321664a58c6a16c7b9ac63d8851d4c4a8a5310a7 [.l 31
    0x5b9c6e29f1b7236c6fbfe57b8bbe969ce0b8288c, .l 31
    0x939f2959b0bcb15e6abbc5696c5aef74df35b949, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x45307d98f8d79c9e7bebfbfc9da19dcb898a930, .i, .l 15
    0x39cc731d0b72dac739ae5b98f521094214438d0a, .l 15
    0x8418a9698e75a92a5adeb529885a0e96216841886] (.i), .i, .i, .l 15
    0x3990931d082ad0b3ad6d6298d53d4969cec51cc539ca7, .i, .l 15
    0x3a109420c94a16859d8f5b129625ca4a10a318e6310e6, .l 31
    0x4b9d27beb25e67695b19d639ad46b385a0f8c1ee4216a, .l 31
    0xd645ce9c5d27ab13cc715b6338c5aafa3a12739cd825cc, .i, .l 31
    0xd435af83e1192736bdb3fe56ddadaf4ac22f8c12d72dc9, .l 15
    0x72a4e741d083ad0b3ad4d5296b5292a39d493a0e7388e6, .i] (.i), .l 31
    0xf5a9d07caad93f37b4b5cdcb7bcebb69d2f19c290839ae725ac, .l 31
    0x7318e6ba0f93df6ad336ce6f8c5f1bb56b494e4d93a2e5c0ce, .l 31
    0xf6320b73e719522ece318bf31fd6f98bded4a4e5493dcc6998c, .i, .i, .i, .l 15
    0x314c64a108425286314b735ae735ae5ad8b52549418e5310c6, .i, .l 15
    0x5398c33a0c95210a5292c52d4d6b5495a8ea42529420c6394e7, .l 31
    0x86b24d949f5946b4cdadaf471fd5f17be2aface4fa2e298ad87] (.i), .l 15
    0x421ce6399484212c52d8b5b9af7358f6a5cc5ad2a425483a4e8414c7, .l 31
    0x16b529cc73e5175254ad2d4b6edae6298d5eb6cd2749c630641eb7356d, .l 31
    0x14c6b60e6be51a5654d5af7d5e1ae733bcd355b5e925ca3083dcf5b94b] (.i)

private lemma ref_s21_0_1 : OddCoverRefuted ps_21_100_2 u_s21_0_1 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_0_1
    (rfl : verifyCert 11 cert_s21_0_1 100 ps_21_100_2 u_s21_0_1
      19 true 0 [] = true)

private def u_s21_0_2 : List ℕ := filterNotResU 5 2 u_s21_0

private lemma hu_s21_0_2 :
    u_s21_0_2.Nodup ∧ (∀ x ∈ u_s21_0_2, x < 100) ∧
      ((false || Nat.ble (2 + 1) ((100 - 1 - 2) % 5)) = true ∨
        ∀ x ∈ u_s21_0_2, 100 - 1 - x ∈ u_s21_0_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_0 (Or.inr (Nat.ble_eq.mp rfl))

private def cert_s21_0_2 : CoverCert :=
  .b 15 (Nat.add 0x94a739ce53a1084a9084a94a5354c5ad8b62d8b5a569425494a10731ce7394a5 (Nat.mul
    2 (Nat.pow 65536 16))) [.b 15 0x311062992749d2b5a5a85294b6b58b7396a531295aca83254631c86
    [.b 15 0x415073a5072292b5b54b5318d5b1ca5a9484a50649d06398a6 [.i, .l 15
    0x419093a9445a98d6a94c5bd8c631494a8e94a0e7320e5, .i, .i, .i, .i, .l 15
    0x629d09399084a12b5a52c52d2c6a92a5a92741ce739ca5, .l 15
    0x30d0849ce64a14a5214a62d8e5a16b4a5074a10639ca7, .i, .i, .i, .i, .i] (.i), .l 31
    0x529b28ce726d277ae2b6cdedfc6b1aedf18a56537b5d36360a, .l 31
    0x82e0c7ca1355276ed6d9c6b9fbdffcd52b9bda757be8f944ea, .l 15
    0x421c684a5273a9495216c4bd8b531ea4ad6b4a908321653a0a6, .i, .l 31
    0x83a0e74a308d6579e2f3967bbc6afae6697acecf9d2517b16b, .l 15
    0x398c641d26429295a94b6b1ad739a85b18a6312a425282a0e7, .l 31
    0x6adef6c20facad5b670ce537aeef5ad62f5a42329c5af7a54b, .b 15
    0x1ca621d083254c4b94a6b94f73d8e6b96e4b58a49d0931486 [.i, .l 15
    0x1d06321295218c5a92e629cd6b5a9525693a0e7394a4, .b 15
    0x106199073a56b6a50b6bd8e5b58d53dac5a12a298a8 [.i, .i, .i, .i, .i, .l 31
    0x51d39d1ee8d791bdff9ceed8e4776ac20e73151, .i, .b 15
    0xc2298e64292c4398f4b18b6a5eb72d0a51ce6 [.i, .l 15 0x252649d083a9496bd6b62d686a16b3a8c6,
    .l 31 0x6c5938b651a5675fda72b4f72a4a118adcf, .l 31 0x420babe94c6253c7736b52b4fdad09c92d,
    .i, .l 31 0x3dcc835d58ead1fd675fe2bfeea507496d, .i, .l 31
    0x2d6d63e9695a9feff18b6a98dd6148b20a, .i, .l 31 0x63df18ba52a7e37b5eb396ff7dd22d9b96c]
    (.i), .i, .i, .i, .l 15 0x4a12741ce94254a52ded639ac52d4d420e8394a4] (.i), .i, .l 31
    0x2e0a7c1d3b5618c62b3d66d8fdff3a42916b66f74c88, .i, .l 31
    0x6ba4f745d39d614cda57d6a95de272aca338c26f730f0, .i, .i, .l 15
    0x14c6298c841d4a5994b735cc6b54b628e942129394c4, .i] (.i), .b 15
    0x18291a12448ccc519895254b5a9ef6294a3b5ab3292631c69 [.l 15
    0x218e559cca3a9885ad8b7a9896b5a85ad295210722065, .l 15
    0x41506424e542d6e629a96316a6b549520ca418ea31d03, .i, .b 15
    0xcb1a145488cb5b12a42d6c7bd6b51d8d5296432469 [.i, .i, .l 31
    0x3d8f72e6f9e271b6299b4f3b8ce3face318bde8, .i, .l 15
    0x1925328aa32d4b7bd6a3a9ef3292f429452a486, .l 15
    0x4a0a7399264a54c5358a6b56949deb4a188324a5, .b 15
    0x149225455216c6310c5adef529276294c32469 [.l 15 0x210641548529af5a92a7354943d2839ca8,
    .i, .l 15 0x4210631d49425e752d2a4b1297a8e839ce5, .b 15
    0x169221494adaa3b58c7bd4c51d6a61929 [.i, .l 15 0x4a0e84210a7a54c7354c421e951ce7, .i, .i,
    .l 15 0x52108420eb5bd095a5ed62cee41908, .b 15 0x29285a50b69dac63dea5a4e961929 [.l 15
    0xb4a1293b96a7318f7b1673a4a8, .l 31 0x16ad35b87ff5fe35efce6a9a672, .l 15
    0x741cca4b50f639ef731475a126, .b 15 0xa425493b8ce5bde962cca79d4a [.l 31
    0x5170dd38aed3ffcea12f5712, .l 15 0x25c86290f3394f6a9064b127, .l 15
    0x2149429a7735ee630cc7192d, .i] (.i), .l 31 0x1593652ce61cffffbfce56eba0e] (.i), .l 15
    0x5a1254a96a7254f5352c49dc95a8e6] (.i), .l 15 0x4a1074210b5254f5a94a62d8a3b94741ce5, .i,
    .i, .i, .i] (.i), .l 31 0x8c1336ba50b6678bf696b5b7894bf6942507c4e9, .l 15
    0x1c44a0c72a18a6350b339ec4acef72d2b428a7, .l 15
    0x3a0a639d09425496b54a52d8c4ad0e620e8620a4, .i] (.i), .l 15
    0x3a0a93992642d0b5314b6b16a62d2a59d284a0e841505, .l 15
    0x318a7519474ad0a6312c72dcd634cb51d485290949886, .l 31
    0x6a9ea8b9337bad5bcb3d9da9bcf271bbed58c6304448b, .l 31
    0x4ae298367285691bc318c63bfd3ad5ae3127468da452e, .l 15
    0x391034a0cb41d2b621cb7b16a6b98661d4a39d0939c85, .i, .l 15
    0x3950749d453a90a6358962d4a6b5654ad084a108220a5, .l 31
    0x2d6893952769d38bb35f627dc76b8cbad3c4ad16b9ce, .i] (.i), .l 15
    0x4112539d263a54a4a54b5a5ec631eb6256b4ad494190941c45] (.i), .b 15
    0x32950631ce739d495214b4298a539ae6ad0c6316a4acea424e83a0e8 [.i, .i, .l 31
    0xd4c60c84e107d292a6b33c66baddef58e636b4a707b5d07312b, .i, .i, .l 15
    0x431d06420e84a12a4b18652d296ad6c4a9695a5274992649907, .b 15
    0x195062a0c73ad294290a629cc73988631ac42ccb3a4e8320e8 [.i, .l 31
    0x6b64d6ddca962559d3d6cdf58bbf15a5dd16ce2c9ae10, .i, .i, .l 15
    0x29ce741cc8421284a56b5ad8a531095a5094a10639906, .i, .i, .l 31
    0x298f5b1cdac22fadab6bfbbf666ddccf548ce119c5d2, .i, .i, .i, .i, .i] (.i), .i, .l 31
    0x4a9ce5b9ef9d258a6334bd2d9df3b7a57168da7383a4c831ad, .i, .i] (.i), .l 31
    0x104b5728c20eb46948cb16d6f16de31abd954acad37c24f8c1ae7b1cc, .l 31
    0x729cc83d5184a72b5319bf797cf79ac7777ce676a523282e0f6394d] (.i)

private lemma ref_s21_0_2 : OddCoverRefuted ps_21_100_2 u_s21_0_2 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_0_2
    (rfl : verifyCert 11 cert_s21_0_2 100 ps_21_100_2 u_s21_0_2
      19 false 0 [] = true)

private def cert_s21_0_sk : CoverCert :=
  .c 2

private lemma ref_s21_0_sk : OddCoverRefuted ps_21_100_2 u_s21_0 20 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_0
    (rfl : verifyCert 3 cert_s21_0_sk 100 ps_21_100_2 u_s21_0
      20 false 0 [] = true)

private lemma ref_s21_0 : OddCoverRefuted ps_21_100_1 u_s21_0 20 := by
  refine oddCoverRefuted_of_branch (L := 100) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s21_0.1 hu_s21_0.2.1 hu_s21_0.2.2 ?_ ref_s21_0_sk
  intro rn hrn
  rw [show activeRes 100 5 false u_s21_0 5 =
    [(0, true), (1, true), (2, false)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_0_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_0_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_0_2
  exact absurd hrn List.not_mem_nil

private def u_s21_1 : List ℕ := filterNotResU 3 1 u_s21

private lemma hu_s21_1 :
    u_s21_1.Nodup ∧ (∀ x ∈ u_s21_1, x < 100) ∧
      ((false || Nat.ble (1 + 1) ((100 - 1 - 1) % 3)) = true ∨
        ∀ x ∈ u_s21_1, 100 - 1 - x ∈ u_s21_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21 (Or.inr (Nat.ble_eq.mp rfl))

private def u_s21_1_0 : List ℕ := filterNotResU 5 0 u_s21_1

private lemma hu_s21_1_0 :
    u_s21_1_0.Nodup ∧ (∀ x ∈ u_s21_1_0, x < 100) ∧
      ((true || Nat.ble (0 + 1) ((100 - 1 - 0) % 5)) = true ∨
        ∀ x ∈ u_s21_1_0, 100 - 1 - x ∈ u_s21_1_0) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_1 (Or.inl rfl)

private def cert_s21_1_0 : CoverCert :=
  .b 15 (Nat.add 0x10a73a107421283a9695256b5b18b6318c5a96b5ad2a4250949d0831cc739cc4 (Nat.mul
    0x43 (Nat.pow 65536 16))) [.b 15
    0x4218a8418e841d2b5294b621ab6adaa6358962d4a4a12641ce839905 [.l 31
    0x5a62f64a5093af795b9ab6b58df317bdb12ad2728bdeb83586, .l 15
    0x5194c831d28429485298b5a58b6258c5216b5292832108318e4, .i, .l 31
    0xb4c192841ef8ca93ad31a7db57ae2d9bd6959d2736cd9163d4e, .b 15
    0x28cc8391283ad8b42947631cd5b1ec4b94b621665190841d05 [.i, .l 15
    0x631ce73a5244a9296356b5ad2b5a9895210839d07390a8, .l 15
    0x418e82a0e7525484a18c5ad4b529873ad29424e729ca8, .i, .i, .b 15
    0xcc7394e7531284a96c731af71daa6350d4990942106 [.l 15
    0x29cc831cca6252a5ad0a6352a529a85950642127, .i, .l 15
    0x19242a0ed6292a529c96bded531877b0c842d68, .l 15
    0x20cea31d0a3a8ec53d6b5b54b5b12b7ad09398e8, .l 31
    0x522ac732d37ca74cfef8e5b17c5e16936af5424e, .l 15
    0x2a10932129425696398952d6b5a14b324a741d28, .i, .i, .i, .i, .i, .i] (.i), .l 15
    0x729526321264a92a4b98b625665a0cc4a50849ce73a0e7, .i, .l 31
    0x6c1ae7bd318d294866d6cde5a93b2fa52917ba2e6b24d, .i, .l 15
    0x7320c832507525075396b5254a5a5484a5084150731ce7, .i, .l 15
    0x731d062a5054a9284a58a62d6b59d494acc83a108494e7] (.i), .l 31
    0x75bdcc8ae30a4a55be330cdb58d4f17ad6d4ad64e93e0e7ad6c, .l 31
    0x531af7ba518d2f3c5f3bbe63aceb19bded4a4a7293d906bd68, .l 15
    0x5298aa399084192b52d2e5ad6b6318d5a18b5292a4990739506, .i, .i, .i] (.i), .l 15
    0x7394c64a0e73a9085a12c5358b5b58b6b1474a90a4a0e93a126320a7, .l 31
    0x95b94d7420b94232a5ad8bd35cbdf9acdb3abe6b29c6928c15173609, .l 31
    0x16c63dce84212a52779d2d4b3f5bd5b79aeab8bdaaf9cdf2741cd6a98a, .l 15
    0x8739d064a5275216952d8c625ad731ab531695a509428e7398e631ca4, .b 15
    0x72248939ce94a0aa52d2d3a5a95b5ca6318b521284a966318ca31d03 [.l 31
    0x6bdcf7c250a2772b6b11de6dafe2b8de2908dab1b3df07c5e8, .i, .i, .l 31
    0xd6c1b183e0f94e94b52b78c717c5ed5c5b33b4a3683e307396c, .l 15
    0x72a0e74a129325494ad295a9ab62d6b4216a4a56831ce841906, .l 31
    0xf6b9cf935f27c6b2bdb149deb8ce393be271ab6337418e7b567, .l 15
    0x419253212851d4a529eb439c97b1cc631c76a18b524c541ca5, .b 15
    0x3112349d284206b5ad0d4b52a6ad4c6ad694a16b418ca31d03 [.i, .b 15
    0x208b499094206c5b1c8721ab5adaa61d0d69ccb31d03 [.i, .i, .i, .l 15
    0x411283a52751d2a5b9ea5ad6d624e871d0931505, .i, .b 15
    0x246d499093a5ab6b5a772dad6ad674350769921 [.i, .b 15
    0x244e5150a4356f59dcc6b5eb6992b3b4ca [.l 15 0x729d2a42d4c4b92b529ca528ec3a4e6, .l 15
    0x62a90839d2a4b90a7316961d2f3a907, .l 15 0x72a50c4210b4b92a4ade952d075a148, .i, .i, .b
    15 0x489e94292d5bcef5b5cf5b0a93b4ab [.i, .l 15 0x1286a54b5a9cf4b92d629864208b, .l 15
    0x859cc7431867a9ec7a9a73b109, .l 15 0xac4210b7b1497adcb5ad683a8ea, .b 15
    0x1246ad4b531e97a9cf528c93ac8b [.i, .l 15 0x49569424ee338cf620e9228c9, .i, .b 15
    0x411ab4ad4f53d6f5acea42cab [.i, .i, .i, .b 15 0x1467a96a43d4a7a925524a8 [.l 31
    0x92bb7a529fce2fb6b689, .i] (.i), .l 15 0xe74210853d0a421087a0ea, .i, .l 15
    0xe5621096a5e96a16a628ed] (.i), .i] (.i), .l 31 0x248cc5b0a6b0cafbfbb7db39e5b4] (.i),
    .i] (.i), .i, .i, .i, .i, .i, .i, .l 15 0x4150831d296294d7a96a5252a421c641cc4] (.i), .i,
    .l 15 0x1c8c324e839d6b5b1ea61d6e5a9087b12751d04, .i, .i, .i, .i, .i] (.i), .i, .l 15
    0x639ce64a90832d685a5495b18d5a5884a0e741d273a083, .l 15
    0x7320e93a1074a12a5ad2a5a548529683a0e849907314c2, .l 15
    0x6290c83a0e74a94a62ceb5b18b628e85a90941cc93a4e3, .l 15
    0x8298c83a108521496aced4b96b4a969428e94950741ce3, .i, .l 15
    0x214e93a0e93252762dac4ad6a52d6c325694210839104, .l 15
    0x294c7324c6425a7620ee5b9695b18b4a90a4290949ce6, .i, .l 31
    0xe6b9d0855f0a36b89e657b6a96952768466f9520f6b1c4, .i] (.i), .l 15
    0x7324a93a10a39d694a9296ad0e6296d52ce94a52949ca7420e2, .l 31
    0xf54190946508ae71a5b55c3f18c56daad1f4a4e2f5c1ad7ade8, .l 15
    0x8310c9421483292b52d2a5ad4e52d4a7256b42529398c931d06] (.i), .b 15
    0x8939126329274998b4b18a52dee5ad8c525294310b59cc93252532066 [.b 15
    0x4a08931969329ad3b14b5bdea52d285258652ce4495281a426 [.i, .i, .i, .b 15
    0x25235188c4a9cc4a56a7bd8969d496b1461a4ab41166 [.i, .i, .l 15
    0x20e54a149531e84a52e699686294a394e64208c, .i, .l 31
    0x5225b27139e211b53ffbd32ec6f3574d578a2d3, .i, .l 31
    0x93d12732b487a51873d37de39bd6746457482a48, .i, .i, .i, .i, .i] (.i), .i, .i, .i, .i, .l
    15 0x398c93a1496252872d6c6354a6a1674290b324c848cc5, .i, .i, .i, .i] (.i), .b 15
    0x63a0a6325274a98b5b96c6398d6392a59d4b3a92941d06190a6 [.i, .l 15
    0x73986739d273a1485256c6ad4a5212c528e95a4c739505, .i, .i, .l 31
    0xc7a1cf8c1f1846b3acf98b5f309da33a4e8f946318360e, .i, .i, .i, .i, .i, .i] (.i), .l 31
    0x1ae82dad83e529d231a56f6c66b6b62b4752d3a563083e0f8ad2e, .i, .i, .i, .i, .l 15
    0xc8391293a0e84a10a62d4a5b16a62d4a4a56a420e53a129318c5, .i, .i, .l 15
    0x7308e83a0c84a5495a94b5b54b5b8ea4a9094292732106320a8] (.i)] (.i)

private lemma ref_s21_1_0 : OddCoverRefuted ps_21_100_2 u_s21_1_0 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_1_0
    (rfl : verifyCert 13 cert_s21_1_0 100 ps_21_100_2 u_s21_1_0
      19 true 0 [] = true)

private def u_s21_1_1 : List ℕ := filterNotResU 5 1 u_s21_1

private lemma hu_s21_1_1 :
    u_s21_1_1.Nodup ∧ (∀ x ∈ u_s21_1_1, x < 100) ∧
      ((true || Nat.ble (1 + 1) ((100 - 1 - 1) % 5)) = true ∨
        ∀ x ∈ u_s21_1_1, 100 - 1 - x ∈ u_s21_1_1) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_1 (Or.inl rfl)

private def cert_s21_1_1 : CoverCert :=
  .b 15 (Nat.add 0x18c6318e83a9084a54952d6b5a9ac6b56c6b18b4a94b52128424c941ce6298a5 (Nat.mul
    0xa53 (Nat.pow 65536 16))) [.l 31
    0x16c5bd707b24f94db4adf15c573bbebb975ef6a4ef49d2508bdae739aa, .l 31
    0x14e5c1ea8ca338ca55ad337ae359ad79bbdef4b4a708c5707ba0c7350c, .l 31
    0x1eb6b9d073a3084e92ad214bea17d5af7cdb128d20fac9f06c98d5398c, .b 15
    0x87318e7320eb3a14b42d0c6356e6398d3b1695ad8a421093a525390a6 [.i, .i, .l 31
    0xa631ac6c1f2852919c2f3b7738de2fbcde96bbe519c9f182d6a, .i, .i, .i, .l 31
    0x1705394f5c65094eb67dab8b6ed6c5f54bd2d46c6537466d5b149, .l 15
    0x631ca831929425284a16b6316c4ad6d5298a528e849d28398c7, .l 15
    0xc6318a72a4e95294a4a52c5358c5b0ec5a9694a8c8320e839484, .b 15
    0x339cc7419266218b3b10d7318d7b1a65252c62d084992838ca5 [.l 15
    0x839ce641d083a5485a1495a54b5b929521084a0883a4e5, .i, .l 15
    0x6498a73a0e742d2769d4d52dc952d2a4a5092a106424e4, .i, .i, .b 15
    0x29d06424e86a56c430cf7358e635484ad6941ca93a066 [.i, .i, .i, .i, .i, .i, .i, .l 31
    0x107b21164df493af3c52f6d6ab4b5216a457494d69, .l 15
    0x8420a65190b531895ad8b63daa52109618e651483, .l 15
    0x9390a9425ac42d4a4b52a5b94d3a90a41ccb41486, .l 15
    0x3a5274194f3a98763d8c53d6a4a96b62106328a6, .i, .l 15
    0x841cc541568629294b16a42d4a4256939cc941ca4] (.i), .i, .i, .l 15
    0x829c87425294a9065a52b5b18d5a5485a9473a0c841903, .l 15
    0x10629ca8398e842d0b4a92a5ad8b5ad495248949d0841885, .i, .l 15
    0xe729cc8419065252b32d8b5b14d5250a5a4c7518ca49d03, .i] (.i), .l 31
    0x1e872dec8ba7094ab29e2d7c571ba3779a5a939c1f28c62f8ad69] (.i), .b 15
    0x1867299273a4a85a90b421694ad8b635cc5ad6c4ad6741d0b319253a085 [.l 15
    0xe42a1073a1084a52a41d6a62d6b5ad4b5290852529320e731ce6, .l 31
    0x1cb4adae6c253a3ad47deb2d5b56ce353dded59ce13939ab8b94d, .b 15
    0x60a068415233ad67621874314c7bd6b5310c6a0c959cc922103 [.i, .i, .l 31
    0xc5962f541f88524cb4ef7a66f7b5b71ace919c21263608, .l 31
    0x18e731b06c631a47126527ab5238cd6557c68f83dcf82928, .i, .i, .i, .b 15
    0x32c67519033a96c42ccd4b1ef52d484b529610ea1a123 [.i, .i, .i, .i, .i, .i, .i, .i, .l 31
    0xa58f0bae4faead86ea77ffe978c7119655524687, .i, .i, .i, .i] (.i), .i, .l 15
    0xc72952749d2b4a9494256b6316a3a9483a10a42546314c4, .i, .l 15
    0xa53910641cea4a5674a98a635474ad48521085194821cc3, .i] (.i), .l 15
    0xe5394e6398c83a50a4a9476ad8c6ad695ad294252642527218e4, .i, .i, .i, .i, .i, .i, .i]
    (.i), .b 15 0x87299272a0cb5a10a4294c62d4d6b14e621895ad4649d2831d25494e4 [.i, .i, .l 15
    0x439cc739d28429294a98b5a9cd631aa63569599084a10839ce4, .i, .l 15
    0xa6294e74190a429494a96b4318b3b14c5250a3a5094212549504, .l 15
    0x8739cc54212a4a5475298a52dc75ad4a4a12a419484210649904, .b 15
    0x5414aa3956c61d2952d8d4ad8b5396d3a9aa224c949d23490e5 [.l 15
    0xa7399073a0e84256961d0a5a9465316b52927420c741ca7, .l 15
    0x7398c9429093a94a629685356c39d68625273a4c7394c4, .l 15
    0x4415073a5274a4ad5b1695314b72da9528ea320e841c82, .i, .i, .l 31
    0x12e9b64d74a32b5a4dadf56ce2d2de2769c60d9ba4e52d8a, .l 31
    0xb06b9f16c9ef8be16a66739dad5a62919455194210939c3, .i, .l 15
    0xe4424c73a4e74a1495294b6ad2b52d2a4a1073a0c839ce1, .b 15
    0x224a651d4e6a0ea535ca5352f5b56c50d464a4c951105 [.i, .i, .i, .i, .i, .l 15
    0x320c93a98f3214b5acab5396962cc939d27610e4, .i, .b 15
    0x124cc429a73a98e7ad8d4b5ed6ad664a4c960d05 [.i, .i, .i, .i, .l 31
    0xb2f31ac1b8c7ff9c7659feb169d134d9a2c, .i, .i, .i, .i] (.i), .i, .l 15
    0x5410c941dc84254e5a96a7b56a59d464a50941504, .i, .i, .i] (.i), .i, .i, .l 31
    0xee5b9ce9cdb18c2d1bc6f3c5a94cdaf46d950a422f741c6] (.i), .l 31
    0xa63a2e6c678b4b2ebe357ee3d4d7676e4a75a42319420c9322c, .l 31
    0x10c6b5ed846517d273b56d9beb33c4f17ada339c61274a2e7b1e5, .l 31
    0x1ee5be2e6b5f6ac6778b718bdefba5e53bce359ba538ce2f935e1, .l 15
    0xe43190939d483ad2b5312a5318b41d8a4ad2a5190a3a526398e3] (.i), .l 31
    0x256d6358d73a148ca53b46b78df58e6754cdf17ad2b2946538b62f7b90a] (.i)

private lemma ref_s21_1_1 : OddCoverRefuted ps_21_100_2 u_s21_1_1 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_1_1
    (rfl : verifyCert 8 cert_s21_1_1 100 ps_21_100_2 u_s21_1_1
      19 true 0 [] = true)

private def u_s21_1_2 : List ℕ := filterNotResU 5 2 u_s21_1

private lemma hu_s21_1_2 :
    u_s21_1_2.Nodup ∧ (∀ x ∈ u_s21_1_2, x < 100) ∧
      ((true || Nat.ble (2 + 1) ((100 - 1 - 2) % 5)) = true ∨
        ∀ x ∈ u_s21_1_2, 100 - 1 - x ∈ u_s21_1_2) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_1 (Or.inl rfl)

private def cert_s21_1_2 : CoverCert :=
  .b 15 (Nat.add 0x14c631949421094a16b5294d635cc6b9cd6216b5ad294a1274a107310c6298a5 (Nat.mul
    0xc53 (Nat.pow 65536 16))) [.l 15
    0xa6318e7321084a92962d4b6acec7358d5a98a5ad4932508398c7298a5, .l 31
    0x18b6bdef74a329ce55c66face6dddf39babb1685af0a426e8b1ad7214c, .b 15
    0xc4394e452107525275a98a6a18f635ae5316b52d084252b31c85394a7 [.l 31
    0x973a4d945f39c691ade96ae2f6ce6d395eb58d24fac5d48b168, .l 15
    0xc2414e8424e9499485a9aa5b16d5356c52d094a90b498c639cc7, .i, .l 31
    0xc4bd4e549d29cdf39dabdadb99af797a52bb84e1694e4a5b16e, .b 15
    0x6320890a8c85210562dab631eb5b94b6354b3a50a6a4a6314c8 [.i, .l 15
    0xc339d0749d083a50a535895b1694a52a525273a0c8214a7, .l 15
    0xe5394a741d474254a531695ad8a529274254849ca6314e7, .i, .i, .l 15
    0x6190e851d25499694358c62d8c4a96a61d0a39d2531088, .l 31
    0xf4bd6e8367284eb87e9f2d5b93ad6f4b4a917ca708a16e, .i, .l 15
    0x5398e742148328aa7298a5a9ab5218a51ce932927398a7, .i, .i, .b 15
    0x299234acc859d0462dad63d6e4adae4acc953d25410e9 [.i, .l 15
    0x32208949ceb3a8eb635af5352b6ad463b0a7394a8, .i, .l 31
    0x8ade9bcd719367e9ebb99f71ad73377cfd46cd93, .i, .l 15
    0x291046994b41ccd6352f5b4cb6a546429ca29ce9, .i, .i, .i, .i, .i, .i, .i, .i] (.i), .i]
    (.i), .i, .l 31 0x1c98ade99d274acd9694eb69e2b3d6694bd232949ed8a9ed7396b, .i, .l 15
    0x7218e649d294288b4a9ca4b16c6b5695ad273a5474a8c6318e7, .i, .i] (.i), .b 15
    0x1ca541c8932169428eb6256c6b1ae7b58c62d2b61d474ad0648ce8214e3 [.i, .i, .i, .i, .i, .i,
    .i, .i, .l 31 0x122ca23a25b693677c42d9ae7dfbdb378df156caed5549191e46, .l 31
    0x1ec639e96be13842549c377be739b5ef5b56d4aba349492d6a12e, .i] (.i), .b 15
    0xa6314e5428e94a10b6314a5b10e7356d5adac4ad095210a314c7314c6 [.l 31
    0x86b24d949f5946b4cdadaf471fd5f17be2aface4fa2e298ad87, .b 15
    0x5318a742cc85216b7216b4b9af6256f5a9874b52a314c6310e7 [.i, .i, .b 15
    0x298a73b0a942d6d3a94e6bd8c7b52b32589598c6394e7 [.l 15
    0x8418a9698e75a92a5adeb529885a0e96216841886, .l 31
    0xb73d39639d5cc2d3c67f89eed78d331941b0699f1, .i, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x62a2faadeeae730a6f31c7f52ababc8e970529f2, .i, .l 31
    0xe62ead6be19b6278b6754be3b78ca8f9c9af5be6f] (.i), .i, .i, .i, .i, .l 15
    0x839d083912942d2a3adec5a92a4354b4214739cc621d08, .i, .l 15
    0x10749d08395082b14c42d2c5b16b5a92a31d2739ce8318a6, .i, .l 31
    0x1ca6ba118ba314deb7b63bcc5ef3bda9874630829af6356b, .l 15
    0xe441ce839ce75a5875a58b52d4a52d4642d274a107118c8] (.i), .l 31
    0x18b5b9ef8c9b484ad6962db96759c7695ae6938ce9173dce535ca, .l 15
    0x6314c739d084210a52d4b6296a5b18b5294a421083a0e6410c6, .i, .i, .i, .i, .l 31
    0xc53d917c5f08c9d8a5a38d639cbef56b5a937da1183d6f4b9ad, .i, .i] (.i), .l 31
    0x10b6bdaf74df08cef2a5e96ce77ace7997eb1a8d674952319b9d1641cd, .l 31
    0x256a6c1d0945cc9ca73a56b9d6399cd337b4eda9ce9294a4f9352f6b5a9] (.i)

private lemma ref_s21_1_2 : OddCoverRefuted ps_21_100_2 u_s21_1_2 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_1_2
    (rfl : verifyCert 7 cert_s21_1_2 100 ps_21_100_2 u_s21_1_2
      19 true 0 [] = true)

private def u_s21_1_3 : List ℕ := filterNotResU 5 3 u_s21_1

private lemma hu_s21_1_3 :
    u_s21_1_3.Nodup ∧ (∀ x ∈ u_s21_1_3, x < 100) ∧
      ((true || Nat.ble (3 + 1) ((100 - 1 - 3) % 5)) = true ∨
        ∀ x ∈ u_s21_1_3, 100 - 1 - x ∈ u_s21_1_3) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_1 (Or.inl rfl)

private def cert_s21_1_3 : CoverCert :=
  .b 15 (Nat.add 0x18c839ce84a0ca4a5095a54b5ad6c5ad6b5314b5a92a4a528420e8320e7394a6 (Nat.mul
    0x43 (Nat.pow 65536 16))) [.b 15
    0x83a0e84250a3a92a5b58c42d8e6b94b628eb5214951d0739ce6418a3 [.i, .i, .i, .l 15
    0x82a0c8320e95254a62d0b6318c5a94861d4951cc741cc751865, .l 31
    0x5ad705c5af9cad1b5ed3c739abdab7a6315cce94841cc83d6b, .i, .b 15
    0x39ce742127519486316c3b1ae6b54c51d484a56739d053a0a3 [.i, .l 15
    0x641ce6424c95250a6196a52d2c529494a927321043a4e5, .l 15
    0x24e94a10a429a96b94d33dcf5ad4a51908598e629cc5, .i, .i, .l 15
    0x3a4e8321074252b521a95316c5b1094250941ce831ce5, .l 15
    0x841ce8321064212b52d2c5ad8b5312b59d2731d0739ca4, .i, .l 15
    0x420c92a106419695aceb5b96c5bd6a5a169321682a4c7, .i, .i, .i, .i] (.i), .i, .i, .i, .l 15
    0x621ce7399084a12a4ad09631ad531896b12952508428e6420a6] (.i), .b 15
    0x71a0c64a4e92a16c4b5095252e6ad6d72d696312b6190642cc640cc9 [.l 15
    0x4112539d263a54a4a54b5a5ec631eb6256b4ad494190941c45, .l 15
    0x8320e84a0e44256a6296a52d8a5b5494ad4a3a0e93a0e7414e8, .l 15
    0x631d094250541d495a92a525ab5296d5296952546399263a0c8, .l 31
    0xf5bd718be4c9cebbb4295c67b4af6f59533594ace6d19181d92, .i, .i, .l 15
    0x8320c74a0e94a54952ce75b1ab5296d5a94a4a9084a127318c8, .i, .l 31
    0xe5b9f08421285ab5bd5f7a6319ce356bd6b18ca72841ce629ae, .b 15
    0x394c23a1084a5886a4ec525ee6b1ab6a9ab5ad493a145390e7 [.l 15
    0x299053a0c852d4b5998c6b14c5ad6a4a90831d2929885, .i, .l 31
    0x7b94f7ce1185af6ac7959ef19c7254a560f939f05b92e, .b 15
    0x24c3320e83296e4956a7b18b62da97ad8d4254441108 [.i, .i, .i, .i, .i, .i, .l 15
    0x51d0941ce74b10b4bd8b6296b4314b41d0839126, .i, .l 31
    0x346c7362da4ef2d4bf3bded98f69abca54935b1, .i, .i, .i, .i] (.i), .i, .l 15
    0x39cc839d2b4a14c5a90b62d8e531294a507424e740ca5, .i, .i, .i, .i, .l 15
    0x318c7399083a54a2292d62d4c62d4c5a1084a527418c6] (.i), .b 15
    0x38523424a91196b3310a3a16a5bdeb529886b546528c749108 [.l 31
    0xd645917b2527e2788ba98cca50be2d4945f56ca2c7b567, .l 31
    0xc6bd337b28b95a369d639a5658ce1f4c52728c5ca89d8d, .i, .i, .b 15
    0x1d64428a81196c6a1466258f7a969431c94b08650d29 [.i, .i, .i, .i, .i, .l 31
    0x64d6ea2e2c956d7d4ad09ff8f9c7cf9d56d9a5d0, .i, .l 31
    0x4ec7955737d73abb734c7ff4b45faa4f29a9633, .i, .i, .i, .i] (.i), .i, .l 31
    0xe73193645d0abe759c29ab6338c3695846339be336254b, .l 31
    0xd5bd3272650852767d7568e338c4e568d2917ce0a91970, .l 15
    0x5320a8321075292b3a54b535aa3a94a52908424e8414e6, .i, .i, .i, .l 15
    0x31469415265a1282ad0c5a98c6296c4292a4a906418e7] (.i)] (.i), .b 15
    0x621cc74a0e732d694ad4b631ac6358b525496212b49d07420a7390c5 [.l 31
    0x549ab9b9af9c694c631ed6338fdb18bd715b4e6d94a528b549, .l 31
    0xc4bdd07c20e7ce73a5276d631bbee37be29394d708c22f7bdcb, .l 15
    0x61a1084190952d4b5a96b72d6b7216b5ad285a5064a0c641504, .b 15
    0x48d0632926535e852d6c73d6c5a94852cc961c892a126408a4 [.i, .l 15
    0x621d083a0c94a1666ad895b1ca6216a4210b31d05398c5, .l 15
    0x8221274a1084ad4a51d8b6ad8b5a569428e9398e739866, .l 15
    0x6120a8421095a1485354c5292d4256951d092992739ce6, .l 15
    0x6299274254749d493394c62dab42d493ad2949d27318a5, .i, .b 15
    0x2468315694b5a95318f7b18c4a14c52ce441928328a4 [.i, .i, .i, .l 15
    0x1ca84292b63d2b531ee3b14b5a96831cc8515a5, .l 15
    0x5220e841d297a14b5ad4a4b14c429474a0e829d05, .b 15
    0x24693ad095a54b63deb6354b62d674952932124 [.l 15 0x39ce8421a84ad6b4b14b7a92a599073a0e7,
    .b 15 0x21275a1295318f7b18d5296b4252932123 [.i, .l 15 0x841d287a0ea62dcb529c93a4e842104,
    .i, .l 15 0x72ad486992b5ad2d625e96a9264a924, .b 15 0x4a0cb4254c5bdec6394b5a1294a523 [.l
    15 0x749d4752dcf7b98f4310a39d27, .l 15 0x14a2a4e952dca63d6f79dac5a568, .l 31
    0x22c9c5d7b5bf8c7714dae3394eed, .l 15 0x1063b56a53daf7b9a9631093a122, .b 15
    0x14a3ad495292f7adaa69d6a5a124 [.i, .l 15 0x42d4b49d6b52deb6ad2a32544, .l 31
    0xe4d96d4716eff3db7312ace0a, .l 31 0x949f384618fcfb2dbe9686a51, .l 31
    0x8da958d755ffe7ca72d9a326a] (.i)] (.l 31 0x8cd95a3eb5c6bf9df2b8dc6d59ce69), .l 31
    0x11639b974ef4e4e9697df97c5f17ce4b, .i] (.i), .l 15
    0x6399083a5a952d8b421487210a5210742105, .i, .l 15 0x418c741dc85314d5296a7a90a3a4c732506,
    .i, .i, .l 15 0x739ce842da84a54a5252a71d29414e742524, .i] (.i), .l 15
    0x72a0e74a10a79d295b58a5ad2b52526518e72a106, .l 15
    0x395052a5497a9286bd4952daf5294751948320c5, .i, .l 31
    0x5b9b38c2b3ec234c62b4cd6b694ad29c5cc8b5ea, .i, .i] (.i), .i, .l 31
    0x873dd37be1484eb29e6f4aeaf5c4ed89d64d7c60f8ad8a, .l 15
    0x519ca84212952947629895adaa4a9285a4eb3194731c86, .l 15
    0xc539ce73a1483a52a52d094b1693a14859d683a0e63a0c3, .l 15
    0x398e74a92b4acea5a5ca6a98e52ce9499c7514c929ca5, .l 15
    0x7220a83252742d255298a4a5894b56b3250551d06418c4] (.i), .b 15
    0x394a7421094b1a872dce739ed729ed42da85296641ce5318c7 [.i, .i, .i, .i, .i, .i, .l 31
    0x418b6c9f1a5b1fbefbbd731fe61d5d4ab373def3c1ed, .l 31
    0x529ee63e4e8da7596b1adf2bac46b7bca339c20e645cc, .i, .i, .i, .i] (.i), .l 15
    0x6294e731d2841d2b5ad8b635ac629c65b1293a54841ce841505, .l 15
    0x63a0c941d2842d494ad676318c6ad8b429484290749d07398e6, .l 15
    0x6318e7425084a10a52d6c4ad4b6b0c75ad2a429273a4e841d07, .i, .l 31
    0x18b945d3735d2a4ab6b4e9abd6d8cd2b5952329c5d18ce4b7b0eb, .l 15
    0x62a10741d0a429495256c6ad4e62d884ad8a4a8c9424e739ce6] (.i), .l 15
    0x65220c641ce73a9274256852d6b6adad5218b6314a521284a4e649909, .l 31
    0x1cb739d08c5f38d26f9dad8c5efacdf17d2ad4a4a729c5ef8ba4e7b5cc, .l 31
    0xc535907adf18d27395b16e62f8df314e6f19cd2f4a46305c1eb7b1cc, .l 31
    0x16e641ad8c9f174a568da8cc5f38beed8c6ab89c6b295a0e8424b729cc] (.i)

private lemma ref_s21_1_3 : OddCoverRefuted ps_21_100_2 u_s21_1_3 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_1_3
    (rfl : verifyCert 11 cert_s21_1_3 100 ps_21_100_2 u_s21_1_3
      19 true 0 [] = true)

private def u_s21_1_4 : List ℕ := filterNotResU 5 4 u_s21_1

private lemma hu_s21_1_4 :
    u_s21_1_4.Nodup ∧ (∀ x ∈ u_s21_1_4, x < 100) ∧
      ((true || Nat.ble (4 + 1) ((100 - 1 - 4) % 5)) = true ∨
        ∀ x ∈ u_s21_1_4, 100 - 1 - x ∈ u_s21_1_4) :=
  nodup_lt_sym_filterNotResU (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) hu_s21_1 (Or.inl rfl)

private def cert_s21_1_4 : CoverCert :=
  .b 15 (Nat.add 0x94c531ce949ce84a12b529696318d6b5ac6312b5296a425283a527318c6294c5 (Nat.mul
    0xa62 (Nat.pow 65536 16))) [.b 15
    0xe42a0e34990b4a1475b12d6318d7bdac631a95b0ea3a56832467414a7 [.i, .i, .i, .i, .l 31
    0x9531a894a928d2b8a5f38beb5bd6739ad2b58ce718bd0e7318e, .b 15
    0x48d08124a75a4ea5b0ec6296f7ad4b61d6b5192b3154242048 [.i, .i, .i, .i, .i, .i, .i, .i,
    .i, .i, .l 15 0x5112a224a55a92941d8c5bdeb5b4e85294b295255248a, .i, .i] (.i), .l 31
    0xe5b1ee43e1294a14a56dac675ad6af7c5ad6ad6319c22673929, .i, .i, .i, .i] (.i), .b 15
    0x86318c62a5094212b62d6b5b9697358a62d8c621294a128498c530ce6 [.l 31
    0xb6298e7463094638ad755ceb199dab7bced274e2d9c60e53cae, .l 31
    0x17062e0b742128ce53c5ef8c6efca6af8b5b10a5255941ed691ab, .i, .i, .l 31
    0x354f62d6f7ce339ce979d29bcc777c5697a5e938cab08b56e6a98c, .l 15
    0x8394c64a1094a1095ad2c6b16d6adae5a1685212941ce6390c6, .l 15
    0xc6318c5421074a96b5256d6ad8953529629494292852088394a7, .i, .l 15
    0xe4299084a50941d4a5ad2c79d8d5a94a529285210849525414c3, .b 15
    0x4314c63a5273a54c5b12c69ded62d4b6b0c94a529490c530cc7 [.i, .i, .l 15
    0x6398e8420e832d0b42d8c5a96c539475a0eb49d0639867, .i, .l 15
    0x541ce941ce85296b5216e6b1256a5ca42109398c530ce6, .l 15
    0x529ce939d492b14b52d8c62dab7254b4250741ce7308c5, .l 15
    0xa731d0949ce941d6a6256c6316a6b14741ce739ca740ce5, .i, .l 15
    0x107294c7421484956a5adab6a56d4a96a49d29420a6394e4, .l 15
    0xc7298e83a10842d4a4a94b52d6c5ad4931d493a12838106, .i, .i, .b 15
    0x214e63a1274258c6256e7b58b6b585425494a8c538cc7 [.l 15
    0x7414ca4ace75256a5b52d6214a625083a0e929864, .i, .i, .i, .i, .i, .i, .i, .l 31
    0x845336d9ef95f9996b9a8e77e93df6b4b6889151, .i, .l 31
    0x739af63a16edf78e775db733faca5284a8879a34, .l 15
    0xe7314aa61d08525296a98a529884a1085a547414a5, .l 31
    0xa4bdc9e3dd1be695e6b9cce358a42b39da0b8a48f] (.i)] (.i), .l 15
    0x7298c73a54749d8b5a98d6a5cd635ca5298849d4841cc6390c6] (.i), .l 31
    0x1895b62d7ba908ca39a5f15b7b1ee66dabdf17ad5f384a4e645ad8212d, .l 15
    0x14a629cc741d082a90a4a9695b16c6b0eb6294b6290a4a528320e7394c6, .l 31
    0x35ac73df06c64fb5a12d5295de219e669bad6f3a4e735ca0e835ee5b50a, .l 31
    0x1aa541ad8b1f293a9095717ae756d6fd8e5698ad3128c61363d707aceb, .b 15
    0xc7198a632529425284b16c5b14d6b92b72d6b5ad6842128494c6298c5 [.l 31
    0xd729cf73612a4a8fbd6b7ee31ce435cccad7c424da464f6ad2d, .b 15
    0x730cc529529525293b1ac5ad8d7a1cc4b18c524e74a4e6314c4 [.i, .l 31
    0x18f4c1ce73e0f8c614c6eb8bd6d795ab76c24d7c62e831e8, .i, .l 15
    0x740cc6318e93a52b729874b5ae51d6a5a92839d09398c4, .i, .l 31
    0xd535cc63e3483a8d9f699a5715bd9f77d1518c231735cc, .i, .i, .b 15
    0x41867319694a909335ac5b1ae6a94c5ad483a4e6298a4 [.l 31
    0xac4ee64e729ce35febb6f6fdbd6efbbc60b7adec, .i, .l 31
    0x928af4f237b41f2f7352d7371cf2d57c2ae9aa10, .i, .i, .i, .i, .i, .i, .i, .l 15
    0x519ca94a0e74a58b521ad5356c5a5673a92a29ce6, .l 31
    0x1032e0e7ded4b42b8de33fe6392b6af48472a63d2a, .i] (.i), .i, .i, .l 15
    0xc8121074212a39d29629aa5ad8a51d6a61d0941d07390e5, .l 15
    0x8721d05424e93a52b525ab4b56d5312b2a10939d06298c7] (.i), .l 31
    0x10d4c13264d9284e11c56d7adb786ef54be2b68c27184e104b10e, .i, .i, .l 31
    0xd7a1ac7bdf38c6aeb4abbcdf3bb5fb89db1384a128468c52daf, .i, .i, .i, .l 31
    0x16d235af74ab1a5239a5b1addbb3e5b16b66718c65283d4f5ae0a, .l 15
    0x7120c73a107425085296b5ad4c5b1896a94c4a127424e6318c4] (.i)] (.i)

private lemma ref_s21_1_4 : OddCoverRefuted ps_21_100_2 u_s21_1_4 19 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_1_4
    (rfl : verifyCert 7 cert_s21_1_4 100 ps_21_100_2 u_s21_1_4
      19 true 0 [] = true)

private def cert_s21_1_sk : CoverCert :=
  .c 2

private lemma ref_s21_1_sk : OddCoverRefuted ps_21_100_2 u_s21_1 20 := by
  rw [ps_eq_21_100_2]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21_1
    (rfl : verifyCert 3 cert_s21_1_sk 100 ps_21_100_2 u_s21_1
      20 true 0 [] = true)

private lemma ref_s21_1 : OddCoverRefuted ps_21_100_1 u_s21_1 20 := by
  refine oddCoverRefuted_of_branch (L := 100) (symBroken := true)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s21_1.1 hu_s21_1.2.1 hu_s21_1.2.2 ?_ ref_s21_1_sk
  intro rn hrn
  rw [show activeRes 100 5 true u_s21_1 5 =
    [(0, true), (1, true), (2, true), (3, true), (4, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_1_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_1_1
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_1_2
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_1_3
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_1_4
  exact absurd hrn List.not_mem_nil

private def cert_s21_sk : CoverCert :=
  .b 15 (Nat.add 0x316c5b18c6318c6318c6316c5ad6b5294a4a1294210741cc7318c52906318c41 (Nat.mul
    0x886311085294c5318c739d08421094a52a5296a52d6c6318b5b18b5b16c6 (Nat.pow 65536 16))) [.i,
    .i, .i] (.i)

private lemma ref_s21_sk : OddCoverRefuted ps_21_100_1 u_s21 21 := by
  rw [ps_eq_21_100_1]
  exact oddCoverRefuted_sub_of_verifyCert (Nat.ble_eq.mp rfl) rfl hu_s21
    (rfl : verifyCert 4 cert_s21_sk 100 ps_21_100_1 u_s21
      21 false 0 [] = true)

private lemma ref_s21 : OddCoverRefuted ps_21_100_0 u_s21 21 := by
  refine oddCoverRefuted_of_branch (L := 100) (symBroken := false)
    (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
    hu_s21.1 hu_s21.2.1 hu_s21.2.2 ?_ ref_s21_sk
  intro rn hrn
  rw [show activeRes 100 3 false u_s21 3 =
    [(0, false), (1, true)] from rfl] at hrn
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_0
  rcases List.mem_cons.mp hrn with rfl | hrn; · exact ref_s21_1
  exact absurd hrn List.not_mem_nil

private lemma refuted_21_100 :
    OddCoverRefuted (primeSpecsFrom 100 0) (List.range 100) 21 :=
  ps_eq_21_100_0 ▸ ref_s21

/-- **Subcritical Rank-21 Odd Jacobsthal Bound**: every odd integer $m \ge 1$ with
$\omega(m) = 21$ satisfies `jacobsthal m ≤ 100`. -/
theorem jacobsthal_odd_le_100_of_omega_eq_21 {m : ℕ} (hm : 1 ≤ m) (hodd : ¬ 2 ∣ m)
    (hω : ω m = 21) :
    jacobsthal m ≤ 100 :=
  jacobsthal_odd_le_of_oddCoverRefuted (Nat.ble_eq.mp rfl) refuted_21_100 hm hodd hω

end Nat
