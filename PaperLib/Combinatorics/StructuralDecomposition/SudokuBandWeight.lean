module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuStackStructure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Band Weight Classification and Fast Orbit Evaluator

This module classifies `Matrix.bandWeight` on all 44 gangster classes and all 5 canonical pair
representatives `pairRep = [0, 1, 11, 17, 155]`, proves the exact lookup table `Matrix.WrowTable`,
and builds the kernel-native orbit evaluator `Matrix.evalOrbitFast` together with its master
soundness theorem `Matrix.innerSum_eq_evalOrbitFast`.

## Main declarations

* `Matrix.ortho0Table`, `Matrix.omTable`, `Matrix.bandWeight0Fast`, `Matrix.bandWeight_zero_eq_fast`
* `Matrix.gangRepTable`, `Matrix.bandWeight_gang`
* `Matrix.pairRep`, `Matrix.wrowTable`, `Matrix.bandWeight_pairRep`
* `Matrix.buildTbl`, `Matrix.evalOrbitFast`, `Matrix.innerSum_eq_evalOrbitFast`
-/

@[expose] public section

namespace Matrix

section OrthoAndBandWeightFast

/-- Packed 9-bit indices of the 36 canonical partitions orthogonal to partition `0`. -/
def ortho0Table : ℕ := packWords 162 [
  0x19ccd6331588c3592c560af5429d4ca54f275389b,
  0x1f0f77b3d5dced763adc8e371385b4d96c35da0cf]

/-- Extract the `i`-th partition index orthogonal to `0` (for `i < 36`). -/
def ortho0Idx (i : ℕ) : ℕ := get9 ortho0Table i

/-- Packed 6-bit inverse lookup table for `Matrix.ortho0Idx` (`36` if not orthogonal to `0`). -/
def invOrtho0Table : ℕ := packWords 192 [
  0x924924924924924924924924924924924924924924924924,
  0x924924924924924924924924924924924924924924924924,
  0x924924924924924924924924924924924924924924924924,
  0x924924924924924924924924924924924924924924924924,
  0x903081024924924924924924924924924924924924924924,
  0x92492492492492492490b289224924924907185124924924,
  0x92492491759552492492491349142492492490f38d324924,
  0x9249249249238a182492492491f79d72492492491b699624,
  0x000000000000924924924924924924924924924924924924]

/-- All 36 entries of `Matrix.ortho0Idx` are `< 280` and orthogonal to `0`. -/
lemma ortho0Idx_spec (i : Fin 36) :
    ortho0Idx i.val < 280 ∧ partOrthoFast 0 (ortho0Idx i.val) = true ∧
      get6 invOrtho0Table (ortho0Idx i.val) = i.val := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 36 n then true else
        let q := ortho0Idx n
        Nat.blt q 280 && partOrthoFast 0 q && Nat.beq (get6 invOrtho0Table q) n) 6 0 = true := by
    decide
  have hi := forall_of_checkPow2 hcheck i.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le i.isLt (by decide))
  have hble : Nat.ble 36 i.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

/-- The `i`-th canonical partition orthogonal to `0`, as an element of `Fin 280`. -/
def ortho0Fin (i : Fin 36) : Fin 280 :=
  ⟨ortho0Idx i.val, (ortho0Idx_spec i).1⟩

private lemma invOrtho0_spec (q : Fin 280) :
    (partOrthoFast 0 q.val = true →
      get6 invOrtho0Table q.val < 36 ∧ ortho0Idx (get6 invOrtho0Table q.val) = q.val) ∧
    (partOrthoFast 0 q.val = false → get6 invOrtho0Table q.val = 36) := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 280 n then true else
        let idx := get6 invOrtho0Table n
        if partOrthoFast 0 n then
          Nat.blt idx 36 && Nat.beq (ortho0Idx idx) n
        else Nat.beq idx 36) 9 0 = true := by
    decide
  have hq := forall_of_checkPow2 hcheck q.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le q.isLt (by decide))
  have hble : Nat.ble 280 q.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte] at hq
  constructor
  · intro ht
    simp only [ht, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hq
    exact hq
  · intro hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at hq
    exact hq

/-- Summing `orthoNat 0 q * F q` over `Fin 280` restricts to the 36 indices `Matrix.ortho0Fin`. -/
theorem sum_ortho0 (F : Fin 280 → ℕ) :
    (∑ q : Fin 280, orthoNat 0 q * F q) = ∑ i : Fin 36, F (ortho0Fin i) := by
  have hinj : Function.Injective ortho0Fin := fun i j h ↦ by
    have hv : ortho0Idx i.val = ortho0Idx j.val := congrArg Fin.val h
    have hi := (ortho0Idx_spec i).2.2
    have hj := (ortho0Idx_spec j).2.2
    rw [hv] at hi
    exact Fin.ext (hi.symm.trans hj)
  have hmem : ∀ q : Fin 280, partOrtho 0 q = true ↔ ∃ i : Fin 36, ortho0Fin i = q := fun q ↦ by
    rw [← partOrthoFast_eq]
    constructor
    · intro ht
      have h := (invOrtho0_spec q).1 ht
      exact ⟨⟨get6 invOrtho0Table q.val, h.1⟩, Fin.ext h.2⟩
    · rintro ⟨i, rfl⟩
      exact (ortho0Idx_spec i).2.1
  have hzero : ∀ q : Fin 280, q ∉ Finset.univ.image ortho0Fin → orthoNat 0 q * F q = 0 := by
    intro q hq
    rw [orthoNat_def]
    have hnf : partOrtho 0 q = false := by
      cases hc : partOrtho 0 q
      · rfl
      · exfalso
        obtain ⟨i, hi⟩ := (hmem q).mp hc
        exact hq (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp [hnf]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ortho0Fin))
    (fun q _ hq ↦ hzero q hq), Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ht : partOrtho 0 (ortho0Fin i) = true := (hmem (ortho0Fin i)).mpr ⟨i, rfl⟩
  simp [orthoNat_def, ht]

/-- Packed 18-bit pairs `(q₁, q₂)` for all `36 × 54 = 1,944` mixed stacks starting in `ortho0`. -/
def omTable : ℕ := packWords 288 [
  0x532bc248f43a4d489006131084d5011c8ea0482915ea626a11268759a2c980c47849560e,
  0x62b8602e0169b180667d990c8fb70406110233301c2c58531cd82d6f8ae0c29072ad16b3,
  0x0c9806c636496cb6c93d32dead0318d90038798d0c0193e075e21514c198f0a8142056df,
  0x5511c8eaa482b94ab027215288854a2c960d47045420e0abc468f3683d43a7c1c201967a,
  0x7042dfd0c33b05c4c68031cd62e6f0a9f8290728516a958294228e442515c900692d0a4e,
  0x31900ec42748f8be1a39075ce1514bf18f00863f854de6338a16e0171ad826782990c905,
  0x59a54920f42849540b0ab9c7ce96d3ac3a72211d9aa700d17c80636996cb6d338355d6da,
  0x608ae0a2805aa92ab3542c4248548a254886079251c4d5092894a14329162a826a391291,
  0x14415cb0a81c2456c171b0e02c2179a9bc667e194cafc6140613033337986e385394d42f,
  0x7735c4e7c1d1f9d27a119586c5973944a2e73d3a5aeee2c8d8fc3a6a8d0ac233e09da61f,
  0x492295c86081211e4e5592894ab432b94eb22723d149254a54901042045400b0fb4c68d5,
  0x181a5be6783194cb066142dff0d33b7d88e480394d230600a9f62805a812aa95929c2284,
  0x78944a2f1383cd9af82c900e844658f8aa243909d921f143edcb0086bfc54c07231216c2,
  0x48a69609c26a0d268659a28980b4784d560f0fb247ccb7c3344e72221d1e670121548059,
  0x38329d6cf8a344ec37748d6203307aad14b34e2c0268f4324d349105931064d4b1209096,
  0x790a8c0183e071e21619c41a314814486ae967bae02ea1b9d994707d9b8dcfb754062502,
  0x468452e0f0b3c454f2633d8387c171fd827b0c18058625f970b8bf3db05ecc6310b0fe2e,
  0x07a5d149f57a6c228d442555c91069290a4f5512090aa48ab936af27a152a884fa28940d,
  0x8b3f868e8683b22aea1c1d59671879b8dd0f75455fd1638b2dd8d080344ea38740d1f833,
  0x209b1a8660d178806269970b8d333351c2d931100d8416f8fcbc1a34071ba1619bf1a300,
  0x071251a4d4b92c969743a69649e26a35129059a50920e4284d540c0b3747edf6cb843868,
  0x7e1bcdefc664062703383a19aed8a3bce839658d61e32062a928b34f2c82685482253487,
  0x3db7db0e42c0b0fa306a0a8ac223e099a6201943ddf1481c4c6acb76b3602cc1c9d1d070,
  0x27a3d16924fa508e10418452c0c1034c54d4723604c7c181f5be7b1115858586e948a4dd,
  0x803bce63a650d1f63206259289f58a7422834922d5c870811d1e4f5592c96ab43ab93ab1,
  0x340997e20193eddf008bbfc68ca7733a2acc1d1cdd271881bcdf1066455ff1738ba59cee,
  0x102fc7ec17bb0c4c68219a9e46612150805878948a4f1333c986f72c100d443608fca824,
  0x4da98268e4325134920592d064e4b1249296492694c9b2720d288654a24960b4704d4210,
  0x6cbd616f420a01a87a829e0f1057a42e250c3d351ead98a36d0041798fe203d0828512a9,
  0x0c17c58615f974babf38b01d8c5308b0ea2d740acbe183906dce171ec41b714864487ef3,
  0x5012492a04929138a527a112a874fa24940c468492e100bb9c56e862bb03672169d58071,
  0x7a45611163db55ecda8536cfe42790fa0c3d0825d129f52a70248d43a55489206129084f,
  0x308d8d6376f0d4bc193406dba171ec19b70a8b4207cf26d3da2af4211fdaa7b879e0f10f,
  0x54a4c900e4204d400d0bb746ade67b8836681b9ad94670c9786c6164974bac933b29c4cf,
  0x6a8fe1e3c06a8126a94eaa02684482293488071211a4e4b930989744269509d272351490,
  0x1e43df31486c4c7ed57bb5e16d6219f9e47a831e4f3066b42e270d3d3c9aef78a3e4fc43,
  0x71b384a72179cdbc711115458576e94ca6dd38b799ce32b8b0e62f650acaa22390959221,
  0x48a2d48880791d1c4f5093098a1442913ca727a3916914fa4c8e0f418492c0d10b2456ca,
  0x221f5e67b881e4f3106b45613173dbcdb0f8853e4fa446a0fa0a3c06a59269f53a782483,
  0x7394ca6e733ba188ed2b8d8d239600d4a823340957e211e415f30a8bc247cd47c3622ad6,
  0x5c331aece2ba1176876da2cac165b871a61810afc6ac076b104a681c9a5d067119506c57,
  0x34a61c69d8627cd82a6f8ba0c2c0c34d16db6735c38b743aed98b80b159085764144a2c8,
  0x798dcba0f3c84de00b164193f0c804205cdf4eb8dfee0151b130697d190c8fa703fe1100,
  0x5b06d921805bc06ef3543dc26791aa01467d07974666350978bca13ea8deea8318cd0035,
  0x0c32516d16c33436b6442f1acb80b9550a5869144a2d25c3599ad82c215788868a2caa17,
  0x853f85ade4f39212e0159ad326a82190c90470425fd0a35265c89e8127cd62b6f0b5f82c,
  0x1f9d95a73081707a6355978bcab39ab5dab2318f4ec3f74904b8103784dcc0b163f13f02,
  0x0c94d6c5764950a8c943331b2d02bad912b96daf4a61942871a41505b9882e9593b4266f,
  0x7e1a0d0fc4d3fe170334b7936e186394ce2f4c8ba08280ab497adb6836438855ca259886,
  0x3eba55eec278ccf63a568dc98203c89d562214411cb0c81c2c5c9970a6dfe9a1799dbc69,
  0x2c2dd14ba68af4a41a4206d9015112ac6ead762bc4e791d1edd27d10130664f7311c8ee6,
  0x81394cc304c0b5f4280ab217ad16d33c36845d229ac860d1496e5869950a8d3433599eda,
  0x3789d4222143e9cb0286c045a9871272129a18199be6a831a0d1064d426030d3537d38e2,
  0x1128482a37b2944e6f221c5e6731092c7a4f7811c8ef039bcd4af6278f4e244519049621,
  0x623603ab7432ed84b90a95906575f148a4be5cb09b0c42ba0d76866da28ac155b875a619,
  0x53bb5feea1a1d944737d1b8dcfa753fe250039a89daa78b2a4ec34748e220360cb4d14db,
  0x0717452624b97cbe973f265f09e310a4fe2b790b4ba0e3c849e00c1b44153168044870e9,
  0x69148a4d25cb5986d72ca157a8863a28a8175a86d7e19063c05af24f3e02479159fd327e,
  0x7544dfd143a28ddca8812a4ea35740ddf8360cafd14c76bb0c36b5442f5acb90b9510a59,
  0x310f4d83e6f908b61032849b80c1b3f153028a3f86ee8543ba26ea1a9d54674871b8dd0e,
  0x6daf0a61842875a4160637084df58b8c24651f1b158690816c7a625597cbeab34ab1c6b1,
  0x518e21c320b34978db633683a855c22584870c14d6a575f954aabf43b09b4c62bad512b8,
  0x19439df1681c5470a375a95fea41c9c5d0737e1c8e4fc523fe2b0339ba14aeb8b3bce239,
  0x712c04c79181e9be7e0f930524e6e12090dc3f37d60e2270a4f430560b4981f3c8995623,
  0x5d22dac870d1456e5969954aad343b598ad92cadd16ba63af0a21a4186d7c1611aac5aac,
  0x1d1c1d274881c8e5105244e03173a3a54cec813bce03a510ddf4320b2f978c76cb143683,
  0x7812090f034bc936f5270f4ce434c9089421328992e23193e9df028bc046ea27629a26a4,
  0x5d3099cc32c20d788668a24aa155b075921a11a5c84997aa6c4c652199de469109287a4e,
  0x3eab1eeb18b2cd003e7990a20400d32512d161b383ab6432f184ba0a95506585f14ca6be,
  0x740b8b80e37845cc0d2044167168544884f358bde12f41f201587d821e0f1047a426250a,
  0x5a8717e1a06b985ce84ebb8226f151d530740717052614b980c0973a261dc9d308a4ea2a,
  0x0d2fd12c766b1038b543af598ba0b15108596414ca6c85d33188cd2ca117a8763a24a816,
  0x8a42082f2593e226f41f9fd5a7e871e0f10e7a44e11143f2b5f0b2862ccfe3f791060c40,
  0x1a1ad446a0796c666150980c0a135289c8a7308ccd6346f0e0b60f32845b80d20419670c,
  0x0c1496a585f958acbf44309a0c52c2d514b868aeca41842075901706b7070de53b902265,
  0x831f0f906574262b0d3ebc95ef58b3e4f6435690a1c3c0bb2176d162b403a845c2298488,
  0x3a3794ce1268a4e02f510b8961f3789542241e439f31686c5484ad7aabe12ae219ede47d,
  0x2cad916b963aeca219418717c17122845ca270a984a6f179c1bc740f92c524d6e12492dc,
  0x863e4f44456106083c0baf976c767b1838835ca2d98880c9456c5964958acc9443318ccf,
  0x328952e241e411f30c8bc2c82ac7b2c226ae221e9e67e881f0f9105744e17173f3cd60f6,
  0x1225c709875a704a651c999d06a10128664d7312492e6353a138eb268cccc394c0e09420,
  0x763d44cb748aedd4b8101811c617316cb6e65c3a9eaec30a3976917ca54c0205b899e222,
  0x4db15fcc2151a9306b7d194cafa613fa130035a618a9b86a7cd42a608c20a2c113c52af9,
  0x0614c645950150a8a03fa8db2a62c8c8fc356a8e4a60c3c04da40e164153f0d8042460c1,
  0x7816cb6f05c3d1d6f63123d789277a54be215b095ce220734872d55336426781a9f9467f,
  0x61421ff0a362658c9c81a7cd22b600bdf62c1139d2aef7b3ac4ab6492f1e8b81097d1e62,
  0x2c8f0e83f6590ca40d3704d900e163ed3f03853fc5ec04e31a10c2159a5326c82194cb04,
  0x7caf4ba2347899e01f0732086cb5833c266e1f9d15a7506948785955150a8aa3aab59eb0,
  0x4c8c208290fbc17af9773dc4c8f5ca4dd490119756c6173978bce7483a9eeee30ad926b9,
  0x14c118f0d8142c609961a75fc9a1699d806b7d9a0d0fb4d3fa170235b013ac386b1cce2d,
  0x672c43a781c1ed967f0b124644f6412894c83fb2d62ce278c8f638568e492163c0755418,
  0x5d251e890121716e6278978bcf1483d1daf8312dd28ba77af4b82447095cc1f0c2a872ad,
  0x17199826c829a0d1054d422030c363053cc481b1ccc2e4c0bdf4290fb997aef7c3b44a8e,
  0x6912894d23ab554ed8278f0e2425190c901737075401814be98f03864045e986227a109a,
  0x5cb81ece230a3576907ca50c01f5b89de2230c28086a36c29c3a6e211c5aa750b920784f,
  0x3aa899ea58baa4e834658ea1e3611bc528f9713d84eb7482edc0b90f9811a616e170b8dc,
  0x6a0bca60b3c049a40f1b43d53178044c74cb52b3dfccc1a1d144757d1bcdefa663fa2700,
  0x5a895ba2307b485ed44e3682478159f532800594c50584b154aa9640265b49c2c0a0fa2b,
  0x11b7528e57ab844ab5492f5e8b9109791e6378170b8f05cbd1c2f531a3d7a9272a50bc21,
  0x8a3fc72ca5334224cc1a9cd4676871bcdf0e66449ff143b28da0a681aa4e635650e5f636,
  0x1f1a9586b06944785855154aaaa35ab18aaf2c0f0d43e60910a20d320497c0f1b3ed5303,
  0x111756a616e97cbedd48b81f0e430ad526b87caf0ba224789de02007af888c157b142464,
  0x7d9c8e4fb523fa2b023ab294ecd8bb44e237518ea1c33103c178f9723e04e8f5c24dc091,
  0x4030564c4270a0f42e560bc92153c071541919c39a3178145474a366a9dfca41b9c59475,
  0x31add2aba72af0b62446895b8200caa85eac622c83878171e982800a924504e5f12c96be,
  0x81b44e038510e5f4331037178e57bb8c4a8d5d255e8911216d6e637897cbef148bd1c6f7,
  0x320712c1919be9a3038b40472a2672a224a41c1c19676879c8e50f5244a03163b32d50ce,
  0x0ca5888996ba7438642099da86b0b91c784e6912c96d235b513ad7270f0ce414c9108e17,
  0x70bb04eb6482f1c0ba0f97d1a626e174badc5d381d8e131235789077a4cbe1f5b09dce24,
  0x57b6610d61f1f9587f821e4f3046b422270a3fab1b2af8baccfc3e6a9121e401239d26ef,
  0x0594850574b158ac963b261a09b2b8a0e62a650c0a40b3704590102043d67178544c88d5,
  0x73174bae65d3a9c4eb31a397a9172a4cbc205a899ba240832060ca4db40226e151cd3076,
  0x6b44a1314402b5b4b086accfa3f6a10e0a401237526e575b884cb548af5d4ba101791c63,
  0x2b8c8d234600e8a20c320457c1020415670d8a42486d45836a24d61f9f55a80871e4f30e,
  0x77aecb8224709dcc21082f874c052b1822641a1a5446c06144645750158aca0362898ca5,
  0x569121c3d10b9976ef71bb84e8e5c251c092111716a626e980c0dd49381dce3312d528b8,
  0x1ec39b7178645488ad6bac610ae209eda87f829f0f905574222b0c3fb5162d78bb6cf641,
  0x61aa0366e169c180760a920504d5f13098be3b30150c3268a0e02d510c090153706d401a,
  0x5ca55d4921196d6c6373980c0e7493a9c8ed31ad92ab972aecb62346899b8210d28060a2,
  0x211e9aa80879f0f90f5744a17164035564d886b6cf4425610e083d10b7176e576b904c8d,
  0x6413098c8363293ccd268c8cc374c0e88e163206d2c1a1ec11b70d8b42c86ac6c2ca24ae,
  0x0000000000000000000000000000000000000d258749866a7836641b999946c0b11c644d]

/-- Extract the `k`-th packed 18-bit pair `(q₁, q₂)` from `Matrix.omTable` (`k < 1944`). -/
def omEntry (k : ℕ) : ℕ := (omTable >>> (18 * k)) % 262144

/-- First coordinate `q₁` of the `k`-th pair in `Matrix.omTable`. -/
def omQ1 (k : ℕ) : ℕ := omEntry k % 512

/-- Second coordinate `q₂` of the `k`-th pair in `Matrix.omTable`. -/
def omQ2 (k : ℕ) : ℕ := omEntry k >>> 9

private def checkOMEntry (k : ℕ) : Bool :=
  if Nat.ble 1944 k then true else
    let i := k / 54
    let t := k % 54
    let gc := permOfIdxCode (ortho0Idx i)
    Nat.beq (omQ1 k) (actPartFast gc (mix0P1 t)) &&
      Nat.beq (omQ2 k) (actPartFast gc (mix0P2 t))

private lemma checkOM_0 : checkPow2 checkOMEntry 8 0 = true := rfl

private lemma checkOM_1 : checkPow2 checkOMEntry 8 256 = true := rfl

private lemma checkOM_2 : checkPow2 checkOMEntry 8 512 = true := rfl

private lemma checkOM_3 : checkPow2 checkOMEntry 8 768 = true := rfl

private lemma checkOM_4 : checkPow2 checkOMEntry 8 1024 = true := rfl

private lemma checkOM_5 : checkPow2 checkOMEntry 8 1280 = true := rfl

private lemma checkOM_6 : checkPow2 checkOMEntry 8 1536 = true := rfl

private lemma checkOM_7 : checkPow2 checkOMEntry 8 1792 = true := rfl

private lemma omTable_spec (i : Fin 36) (t : Fin 54) :
    omQ1 (54 * i.val + t.val) = (actPart (permOfIdx (ortho0Fin i)) (mix0Pair t).1).val ∧
      omQ2 (54 * i.val + t.val) = (actPart (permOfIdx (ortho0Fin i)) (mix0Pair t).2).val := by
  let k := 54 * i.val + t.val
  have hklt : k < 1944 := by have := i.isLt; have := t.isLt; omega
  have hchk : checkOMEntry k = true := by
    by_cases h0 : k < 256
    · exact forall_of_checkPow2 checkOM_0 k (Nat.zero_le _) h0
    · by_cases h1 : k < 512
      · exact forall_of_checkPow2 checkOM_1 k (by omega) h1
      · by_cases h2 : k < 768
        · exact forall_of_checkPow2 checkOM_2 k (by omega) h2
        · by_cases h3 : k < 1024
          · exact forall_of_checkPow2 checkOM_3 k (by omega) h3
          · by_cases h4 : k < 1280
            · exact forall_of_checkPow2 checkOM_4 k (by omega) h4
            · by_cases h5 : k < 1536
              · exact forall_of_checkPow2 checkOM_5 k (by omega) h5
              · by_cases h6 : k < 1792
                · exact forall_of_checkPow2 checkOM_6 k (by omega) h6
                · exact forall_of_checkPow2 checkOM_7 k (by omega) (by omega)
  have hble : Nat.ble 1944 k = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  have hdiv : k / 54 = i.val := by have := t.isLt; omega
  have hmod : k % 54 = t.val := by have := t.isLt; omega
  simp only [checkOMEntry, hble, Bool.false_eq_true, ↓reduceIte, hdiv, hmod,
    Bool.and_eq_true, Nat.beq_eq] at hchk
  rw [permOfIdx_eq_perm9OfCode,
    actPart_perm9OfCode_val (validPerm9Code_permOfIdxCode (ortho0Fin i)),
    actPart_perm9OfCode_val (validPerm9Code_permOfIdxCode (ortho0Fin i))]
  exact hchk

/-- Fast kernel-native evaluation of `Matrix.bandWeight 0 p₁ p₂` using `ortho0Table` and
`omTable`. -/
def bandWeight0Fast (p₁ p₂ : ℕ) : ℕ :=
  let pureCnt := sumPow2 (fun i ↦
    if Nat.ble 36 i then 0 else
      let q := ortho0Idx i
      if partOrthoFast p₁ q && partOrthoFast p₂ q then 1 else 0) 6 0
  let mixCnt := sumPow2 (fun k ↦
    if Nat.ble 1944 k then 0 else
      let e := omEntry k
      if partOrthoFast p₁ (e % 512) && partOrthoFast p₂ (e >>> 9) then 1 else 0) 11 0
  12 * pureCnt + 6 * mixCnt

/-- `Matrix.bandWeight0Fast` computes `Matrix.bandWeight 0 p₁ p₂` exactly for all `p₁, p₂`. -/
theorem bandWeight_zero_eq_fast (p₁ p₂ : Fin 280) :
    bandWeight 0 p₁ p₂ = bandWeight0Fast p₁.val p₂.val := by
  have hstep : bandWeight 0 p₁ p₂ =
      ∑ q₀ : Fin 280, orthoNat 0 q₀ *
        (12 * (orthoNat p₁ q₀ * orthoNat p₂ q₀) +
          6 * ∑ t : Fin 54,
            orthoNat p₁ (actPart (permOfIdx q₀) (mix0Pair t).1) *
              orthoNat p₂ (actPart (permOfIdx q₀) (mix0Pair t).2)) := by
    rw [bandWeight_def]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    have hr : ∀ q₁ q₂ : Fin 280,
        stackMult q₀ q₁ q₂ * orthoNat q₀ 0 * orthoNat q₁ p₁ * orthoNat q₂ p₂ =
          stackMult q₀ q₁ q₂ * (orthoNat 0 q₀ * (orthoNat p₁ q₁ * orthoNat p₂ q₂)) :=
      fun q₁ q₂ ↦ by
        rw [orthoNat_symm q₀ 0, orthoNat_symm q₁ p₁, orthoNat_symm q₂ p₂]; ring
    simp_rw [hr]
    rw [sum_stackMult_eq q₀ (fun q₁ q₂ ↦ orthoNat 0 q₀ * (orthoNat p₁ q₁ * orthoNat p₂ q₂))]
    rw [← Finset.mul_sum]; ring
  rw [hstep, sum_ortho0, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold bandWeight0Fast
  refine congrArg₂ (· + ·) (congrArg (12 * ·) ?_) (congrArg (6 * ·) ?_)
  · rw [sum_fin_eq_sumPow2 (N := 36) (d := 6) _ (by decide)]
    refine congrArg (fun f ↦ sumPow2 f 6 0) (funext fun i ↦ ?_)
    by_cases hi : i < 36
    · have hble : Nat.ble 36 i = false := by
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      simp only [hi, dite_true, hble, Bool.false_eq_true, ↓reduceIte, orthoNat_def,
        ← partOrthoFast_eq]
      change (if partOrthoFast p₁.val (ortho0Idx i) = true then 1 else 0) *
          (if partOrthoFast p₂.val (ortho0Idx i) = true then 1 else 0) = _
      cases partOrthoFast p₁.val (ortho0Idx i) <;> cases partOrthoFast p₂.val (ortho0Idx i) <;> rfl
    · have hble : Nat.ble 36 i = true := by simp only [Nat.ble_eq]; omega
      simp [hi, hble]
  · let e : Fin 36 × Fin 54 ≃ Fin 1944 :=
      { toFun := fun it ↦ ⟨54 * it.1.val + it.2.val, by have := it.1.isLt; have := it.2.isLt; omega⟩
        invFun := fun k ↦ (⟨k.val / 54, by have := k.isLt; omega⟩,
          ⟨k.val % 54, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨i, t⟩ ↦ by
          have := t.isLt
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv e _
      (fun k : Fin 1944 ↦
        orthoNat p₁ (actPart (permOfIdx (ortho0Fin (e.symm k).1)) (mix0Pair (e.symm k).2).1) *
          orthoNat p₂ (actPart (permOfIdx (ortho0Fin (e.symm k).1)) (mix0Pair (e.symm k).2).2))
      (fun it ↦ by simp)]
    rw [sum_fin_eq_sumPow2 (N := 1944) (d := 11) _ (by decide)]
    refine congrArg (fun f ↦ sumPow2 f 11 0) (funext fun k ↦ ?_)
    by_cases hk : k < 1944
    · have hble : Nat.ble 1944 k = false := by
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      simp only [hk, dite_true, hble, Bool.false_eq_true, ↓reduceIte, orthoNat_def,
        ← partOrthoFast_eq]
      let i : Fin 36 := ⟨k / 54, by omega⟩
      let t : Fin 54 := ⟨k % 54, Nat.mod_lt _ (by decide)⟩
      have hspec := omTable_spec i t
      have hkeq : 54 * i.val + t.val = k := by dsimp [i, t]; omega
      rw [hkeq] at hspec
      have he1 : (e.symm ⟨k, hk⟩).1 = i := rfl
      have he2 : (e.symm ⟨k, hk⟩).2 = t := rfl
      rw [he1, he2, ← hspec.1, ← hspec.2]
      unfold omQ1 omQ2
      cases partOrthoFast p₁.val (omEntry k % 512) <;>
        cases partOrthoFast p₂.val (omEntry k >>> 9) <;> rfl
    · have hble : Nat.ble 1944 k = true := by simp only [Nat.ble_eq]; omega
      simp [hk, hble]

end OrthoAndBandWeightFast

section GangstersAndWrow

/-- Packed 26-bit gangster triples `(a_k, b_k, w_k)` for all 44 gangster classes (`k < 44`). -/
def gangRepTable : ℕ := packWords 208 [
  0x1005005200a01300100421360010088004016003000802400000,
  0x0843004604001100f804403c011009804601e011007004401801,
  0x0c1182c58360b0e0c82c30300b100b02c314c010e48804310e01,
  0x132a82c60960b102402c28700b0e1b02c40640b0c1382c384a0b,
  0x0820044299e0b133b02c34e80b123582c3cc20b0e2f82c5cae0b,
  0x000000000000000000000000000a6ca6c398a112b3204440b011]

/-- 26-bit packed entry for gangster class `k < 44`. -/
def gangEntry (k : ℕ) : ℕ := (gangRepTable >>> (26 * k)) % 67108864

/-- First non-zero partition index `a_k` of gangster class `k < 44`. -/
def gangAVal (k : ℕ) : ℕ := gangEntry k % 512

/-- Second non-zero partition index `b_k` of gangster class `k < 44`. -/
def gangBVal (k : ℕ) : ℕ := (gangEntry k >>> 9) % 512

/-- Weight `w_k = bandWeight 0 a_k b_k / 12` of gangster class `k < 44`. -/
def gangW (k : ℕ) : ℕ := gangEntry k >>> 18

private def checkGangEntry (k : ℕ) : Bool :=
  if Nat.ble 44 k then true else
    let a := gangAVal k
    let b := gangBVal k
    let w := gangW k
    Nat.blt a 280 && Nat.blt b 280 && Nat.beq (bandWeight0Fast a b) (12 * w)

private lemma checkGang_0 : checkPow2 checkGangEntry 3 0 = true := rfl

private lemma checkGang_1 : checkPow2 checkGangEntry 3 8 = true := rfl

private lemma checkGang_2 : checkPow2 checkGangEntry 3 16 = true := rfl

private lemma checkGang_3 : checkPow2 checkGangEntry 3 24 = true := rfl

private lemma checkGang_4 : checkPow2 checkGangEntry 3 32 = true := rfl

private lemma checkGang_5 : checkPow2 checkGangEntry 3 40 = true := rfl

/-- Bounds and exact band weight for every gangster representative `k : Fin 44`. -/
lemma gang_spec (k : Fin 44) :
    gangAVal k.val < 280 ∧ gangBVal k.val < 280 ∧
      bandWeight0Fast (gangAVal k.val) (gangBVal k.val) = 12 * gangW k.val := by
  have hchk : checkGangEntry k.val = true := by
    by_cases h0 : k.val < 8
    · exact forall_of_checkPow2 checkGang_0 k.val (Nat.zero_le _) h0
    · by_cases h1 : k.val < 16
      · exact forall_of_checkPow2 checkGang_1 k.val (by omega) h1
      · by_cases h2 : k.val < 24
        · exact forall_of_checkPow2 checkGang_2 k.val (by omega) h2
        · by_cases h3 : k.val < 32
          · exact forall_of_checkPow2 checkGang_3 k.val (by omega) h3
          · by_cases h4 : k.val < 40
            · exact forall_of_checkPow2 checkGang_4 k.val (by omega) h4
            · exact forall_of_checkPow2 checkGang_5 k.val (by omega) (by have := k.isLt; omega)
  have hble : Nat.ble 44 k.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; have := k.isLt; omega
  simp only [checkGangEntry, hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Nat.blt_eq, Nat.beq_eq] at hchk
  exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩

/-- Exact `bandWeight` identity for all 44 gangster representatives. -/
theorem bandWeight_gang (k : Fin 44) :
    bandWeight 0 ⟨gangAVal k.val, (gang_spec k).1⟩ ⟨gangBVal k.val, (gang_spec k).2.1⟩ =
      12 * gangW k.val := by
  rw [bandWeight_zero_eq_fast]
  exact (gang_spec k).2.2

/-- The 5 canonical `Stab(0)`-orbit representatives `[0, 1, 11, 17, 155]` in `Fin 280`. -/
def pairRep (c : Fin 5) : Fin 280 :=
  match c with
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨11, by decide⟩
  | ⟨3, _⟩ => ⟨17, by decide⟩
  | ⟨4, _⟩ => ⟨155, by decide⟩

/-- Packed 280-byte band-weight row `bandWeight 0 (pairRep c) p / 12` for `c = 0..4`. -/
def wrow0 : ℕ := packWords 256 [
  0x1030101010101010101010301010101010101010103030303030303030303090,
  0x1010101030101010101010101010301010101010101010101010101010101010,
  0x1010101010301010101010101010103010101010101010101030301010101010,
  0x1010101010101010301010101010101010103010101010101010101010101010,
  0x1008080808101010101010101010101010101030101010101010101010303010,
  0x1010101010101010101010301008080808101010101010080808081010101010,
  0x1010101010080808081010101010100808080810101010101008080808101010,
  0x1010301010101008080808101010101010080808081010101010100808080810,
  0x0000000000000000101010101010301010101010101010103010101010101010]

/-- Packed 280-byte band-weight row for `pairRep 1 = 1`. -/
def wrow1 : ℕ := packWords 256 [
  0x1010101818181810101010101018181818101010101030484848483030303030,
  0x1018181010101010181810181810101010181810181810101010101818101818,
  0x1810181810101018181818101010101010181818181010101010101010101818,
  0x1010181810181810101010101818101818101010101818101818101010101018,
  0x0c0e0e0e0e0c181810100c0e0e0e0e0c18181010080c0c0c0c08101010101010,
  0x10100c0e0e0e0e0c181810100e0e0c0c0e0e101818100e0e0c0c0e0e10181810,
  0x101010100e0e0c0c0e0e101818100e0e0c0c0e0e101818100c0e0e0e0e0c1818,
  0x0e0c101018180c0e0e0e0e0c101018180c0e0e0e0e0c10101818080c0c0c0c08,
  0x0000000000000000080c0c0c0c08101010100c0e0e0e0e0c101018180c0e0e0e]

/-- Packed 280-byte band-weight row for `pairRep 2 = 11`. -/
def wrow2 : ℕ := packWords 256 [
  0x0c100c16160e0e0c101010101018181818101010101010181818181010101010,
  0x0c0e0e100c0e0a0a0c0e0c0e0e10080c0c0e0e0c0e0e0c100c0e0e0c0c080e0e,
  0x0e0c13130e180e171713130e18181818101818181810101010100c0e0a0a0c0e,
  0x0d0d120f121317180e130d0d120f121317180c121213130e171716180e0f0f0e,
  0x0e0f0f0e0e0c13130e180c121213130e171716180e131317170e181818180e13,
  0x0c100a0d0d12120c0f0f0e10130e0d0d0f1212171318130e0d0d0f1212171318,
  0x0d0d0e100d0d0a0d0e130d130e100d0d0a0d0e130d130e100a0d0d0f0f0e1212,
  0x12130e0f1718120d0d0e0f1713121318120d0d0e0f17131213180c0a0a0d0d0e,
  0x00000000000000000c0a0a0e0c0e0c0e0e10120d0d1312130e0f1718120d0d13]

/-- Packed 280-byte band-weight row for `pairRep 3 = 17`. -/
def wrow3 : ℕ := packWords 256 [
  0x16101010100c0e0e0c1616101010101018181018181010101010181810181810,
  0x0c0c0c0c100e100e100c0c101616100e100e100c0c1016161010100c0e0e0c16,
  0x0f0f0e1717181010100e0f0f0e17171810101010181810181810100e0e0e0e08,
  0x0f0f0f0c0e0e161618171817181616182b2b18171817181616182b2b1010100e,
  0x0e100f100f100e181717171716181818162b2b18171716181818162b2b18100f,
  0x0f180e0e0c1010100c1616100c0f0f0f0f1016160e0e0e100f100f100e181717,
  0x0f180f180e0f0f10101817170e100f0f0e0f0f180f180f180f0f0e0f0f180f18,
  0x1616101010100e0f0f10101817170e100f0f0e0f0f180f180f180f0f0e0f0f18,
  0x00000000000000000f0f0e0e1717181010100f0f0e0e1717181010100e0e0c0c]

/-- Packed 280-byte band-weight row for `pairRep 4 = 155`. -/
def wrow4 : ℕ := packWords 256 [
  0x0d0c100f0f0e0f0d0d0e0f0e0f100f0e0d0f0d0f0e0e0c0e0e0e0c0e0c0e0e08,
  0x0a0d0f0e0e0e0d0f0e100d0f0f0f0e0e0d0d0f0f0f0e100f0f0f0e0d0d0a0d0a,
  0x0e0d0e0d0f0e0f0e0f0d0d0a0a0d0d0c0f0f100f0d0e0d0e0f0e0c0d0d0d0a0f,
  0x0e0e0d100d0f0f0f0c0d0a0d0d0f0a0d0e0f0e0f0d0d0e0f0e0f0f10100f0f0f,
  0x0e0c0c0c080e0e0e0e0e0e0d0f0d0e0f100f0f0e0f0d0e0d0f0e0f100f0e0e0f,
  0x0d0d0d0a0d0a0d0d0f0f0e0c0f0a0a0c0e0d0d0d0f0d0d0a0a0e0c0f0d0d0d0f,
  0x0f0d0d0d0e0a0a0a0a0a0e0a0e0a0d0e0a0a0c0d0f0d0f0d0f0a0e0a0c0d0d0f,
  0x0d0e0e0f100f0d0c0a0a0e0d0f0d0f0d0a0a0a0a0a0e0e0a0e0a0d0a0c0a0e0f,
  0x00000000000000000a0d0d0d0a0d0c0f0f0e0d0e0e0f0d0f0e100f0f0d0f0f0e]

/-- Selector for the 5 packed band-weight rows `wrow0..wrow4`. -/
def wrowTable (c : Fin 5) : ℕ :=
  match c with
  | ⟨0, _⟩ => wrow0
  | ⟨1, _⟩ => wrow1
  | ⟨2, _⟩ => wrow2
  | ⟨3, _⟩ => wrow3
  | ⟨4, _⟩ => wrow4

/-- Packed 45-bit gangster equivalence witnesses for `pairRep 0`. -/
def wrowWit0 : ℕ := packWords 270 [
  0x219d14c840030ec8a64200168754321000c33aa19080061d950c840030eca8642000,
  0x21d950c840044210eca860187643521000c33a1a908005a1d0d484002d0e8a642001,
  0x21d950c84006d0e8a6420028674532100143b229908009a1d50c840050cea8642002,
  0x1a1d4d0840050cea684200287653421001108433aa1805da150c84006f0ca8642003,
  0x1da14d084006f0ca684200387653421001b43a1a90800a19d0d4840050ec86a42002,
  0x219cd14840050ec68a42002687354210014339aa10800a1d8d5084004420d0ea8601,
  0x150de1884006a870ec4200376835421001bc31aa10800e1d8d5084006d0e68a42002,
  0x150da1c840048a70ce42002543867210012a1bb410800d14e1d884004a870ec42002,
  0x10d61d884004a690ec4200253478621001a9a43b10800e1d884150c028a6d0e42002,
  0x219c84150c0286ad0e420025346872100121ac339080094d219c84004a68ed042003,
  0x0d5219c840046a8ed042003345876210011aa43b108008d51e18840066a90ec42003,
  0x21d950c480044210ec8a601687210543009a2b43908008d51a1c8400468b0ce42002,
  0x21d950c48006d0e8a6240028674531200143b229890009a1d50c480050cea8624002,
  0x1a1d4d0480050cea682400287653412001108433a29805da150c48006f0ca8624003,
  0x1da14d048006f0ca682400387653412001b43a1a89000a19d0d4480050ec86a24002,
  0x219cd14480050ec68a24002687354120014339aa09000a1d8d5048004420d0e8a601,
  0x150de1848006a870ec2400376835412001bc31aa09000e1d8d5048006d0e68a24002,
  0x150da1c480048a70ce24002543867120012a1bb409000d14e1d848004a870ec24002,
  0x10d61d848004a690ec2400253478612001a9a43b09000e1d884114c028a6d0e24002,
  0x219c84114c0286ad0e240025346871200121ac338900094d219c48004a68ed024003,
  0x0d5219c480046a8ed024003345876120011aa43b090008d51e18480066a90ec24003,
  0x150e1d840806420d0e86a01687210453009a2b43890008d51a1c4800468b0ce24002,
  0x1a1c84114c04d0e420a86028672105430143b1082a1808d521d840806a690ec20403,
  0x0d51e1840806a68f0c2040354378610201908433a1a8061d884114c050ce4208a602,
  0x21d848114c050ce2408a602687120453013438902a180a19c48150c050ec240a8602,
  0x21d950c840090ec204a68023548761020129a43b08100a1d8d50408050eca6820402,
  0x219cd50408050cea6820402876102354013c32299080121d914c84008f0ca8642004,
  0x219d14c84008ed0a86420048675432100243388129a008d161d840804a870ec20402,
  0x10d61d8408048a70ec2040268735410201343a9a08100a19c408d5004ed08a642004,
  0x1a1c408d5004cf08a6420046874532100233c2a1908011a1d50c84008d0e204a6802,
  0x219c40950c050ec204a860235476810201a9a3b408100d50dda0408064210ec86a01,
  0x21d8d14408050eca862040287610245301433881229809a1c40914c04d0e204a8602,
  0x21d90d484008f0ca68420048765342100243b09029a008d5219c40804a690ce20402,
  0x0d1619c40804a870ce2040286734510201433aa188100a1d8480d5004f0c86a42004,
  0x219c480d5004ed086a42004867435210023b429a10801219d4d0840090ce240a6802,
  0x1a1d4d084008d0e240a680243586710201229c33881009a1cd1440804d0ea8620402,
  0x21d90d4408050ec8a6204026871203540133c21a908011a1d0d484008cf0a6842004,
  0x21d8d1484008f0c6a8420048763542100243b10829a008d51a1c40804a68d0e20402,
  0x0d15a1c40804a86d0e2040286743510201433a2988100a1d8840d5004f0c68a42004,
  0x219c840d5004ed068a42004867345210023b41aa10801219cd50840090ce420a6802,
  0x1a1cd5084008d0e420a680243568710201229b43881009a1d0d440804d0e8a620402,
  0x21d94d0408070eca86204036872103540133c1a2908011a1cd1484008cf06a842004,
  0x1a1c4090d404d0e20468a026871204350134390821a809a1c8410d4030ec6a820403,
  0x219c8410d402f0c6a82040378653410201bc32a188100da1c840d1404d0e24068a02,
  0x219c840d14050ce24068a02867102435014338811a280a19c4810d4050ce42086a02,
  0x21d84810d4050ec42086a0287621043500bb41aa08100dda14d040806ed0a8620403,
  0x000000000000000000000008762103450143b0901a280a1d84090d4050ec20468a02]

/-- Packed 45-bit gangster equivalence witnesses for `pairRep 1`. -/
def wrowWit1 : ℕ := packWords 270 [
  0x21d950c8400c86acf04200578654321002c3b2a19080161d590c841830eca8642041,
  0x21d590c8410f0eca864200743568721002c3b29a108019e194d08400cf0ca8642006,
  0x21d590c84114f0ca864200a8765432100543b2a1908025e1950c840110eca8642008,
  0x1e194d0840110eca684200887563421043c3b29a10801e1d950c84016f0ac864208a,
  0x21d94d084016f0ac684208a875634210453c329a10802a1d94d0840150eca6842009,
  0x21d94d08401d0eca684200d7865432100743b2a190803a1d950c8401b0eca864200c,
  0x21d590c8411b0eac864208c436587210461a32c39082350d961c8411af0ca684200e,
  0x10d5a1c8401a68acf04200e4356782100743ab1a108234d15a1c8401c86ad0e4200e,
  0x10d5a1c8401086ad0e4200a4365872104521ab4390802d0d5a1c8401868ad0e4200d,
  0x10d5a1c8400e86cb0e4208743568721004a1ab3c1080210d59e08401486caf04208a,
  0x0d159e08401468caf04208a345687210041a2b43908028d1961c8411468ad0e4200b,
  0x21d590c4810f0eca8624007345687210039a32c390821cd15a1c8401268acf042008,
  0x21d590c48114f0ca862400a8765431200543b2a1890025e1950c480110eca8624008,
  0x1e194d0480110eca682400887563412043c3b29a09001e1d950c48016f0ac862408a,
  0x21d94d048016f0ac682408a875634120453c329a09002a1d94d0480150eca6824009,
  0x21d94d04801d0eca682400d7865431200743b2a189003a1d950c4801b0eca862400c,
  0x21d590c4811b0eac862408c436587120461a32c38902350d961c4811af0ca682400e,
  0x10d5a1c4801a68acf02400e4356781200743ab1a090234d15a1c4801c86ad0e2400e,
  0x10d5a1c4801086ad0e2400a4365871204521ab4389002d0d5a1c4801868ad0e2400d,
  0x10d5a1c4800e86cb0e2408743568712004a1ab3c0900210d59e04801486caf02408a,
  0x0d159e04801468caf02408a345687120041a2b43890028d1961c4811468ad0e2400b,
  0x21d590c409190eca862040c345687120039a32c389021cd15a1c4801268acf024008,
  0x1e1950c48020f0ca86420108765432100843b2a190803cd15a1c4081686ad0e2040b,
  0x0d1961c4091486cb0e2048a87564310246c3b29a08101e1d950c4801f0eca8624010,
  0x10d59e0408210eca862401178654312008bc32a19080461d950c8402286acf002410,
  0x21d590c8412286ad0e042103456871020521ab4388102a1d950c4081b0eac6820487,
  0x21d950c4081d0eca68204084356872010843ab21890245e1590c48122f0ac8642091,
  0x21d950c480250eca864201287563420148c3b29a100844d15a1c4081086ad0e2040e,
  0x10d5a1c4081068ad0e2040e786543102073c329a0810221d94d0084230eac6804291,
  0x1e194d008422f0ac6804291786543120093c32a1908049e158d080522f0ca6840211,
  0x21d94d08402286ad0e024103465781024521b2bc08122a1d58d04091b0eca8620407,
  0x21d94d04081b0eac86204874356871020843b29a090045e194d048022f0ca6842011,
  0x1e158d048122f0ac684209187563421048a1ab3c010840d159e04081486acf02040a,
  0x0d159e04081086acf02040e8765341020743b2a18810210d59e0804210eac6824091,
  0x21d950c084230eac86042918765341200943b29a10804a1d590c805230eca8640211,
  0x1e1590c80522f0ca8640211435678102041a2b3c081039e194d04081cf0ca8620408,
  0x21d94d0408130eca862040978654302108bc2b21810a45e194d048024f0ca6842012,
  0x21d94d040824f0ca86204128765431020943b2a190083cd15a1c4081286ad0e20409,
  0x0d1961c4090e86ad0e2040d8765341020543b2a188102a1d950c0841ef0ca6820412,
  0x21d950c08420f0ac860249178563410248bc2b1a009245e1590c409230eca8640210,
  0x21d590c40922f0ca8640210436587102439a2b43881035e194d040814f0ca862040a,
  0x21d58d0409150eac862048a7865430210843ab218092461d58d0409230eac6802491,
  0x1e194d040822f0ca680241178654310208bc32a1881040d15a1c4080e86cb0e2048d,
  0x10d5a1c4080e68cb0e2048d785634102453c2b21881229e1950c04820f0ca8602411,
  0x21d950c048210eca860241187653410208c3b29a0090461d950c408230eca8620410,
  0x10d59e0480210eca862040f4356871020621b2c38812321d94d0408170eca862040b,
  0x0000000000000000000000087654301207a1ab3c1080410d5a1c4802086ad0e42010]

/-- Packed 45-bit gangster equivalence witnesses for `pairRep 2`. -/
def wrowWit2 : ℕ := packWords 270 [
  0x219d14c840950ec8a64204968754321024433aa19081221d590c8420f0eca8642042,
  0x21d5908c418420468cb0f0787643521026c33a1a908139a1d0d48409cd0e8a64204a,
  0x2191d48c41950c8e64a20ce6847325106743a329188325a15d08c41910cae84620c8,
  0x1e1950c840270eca8642013103256487648811aa3439261d18c94419ad08ea4620ca,
  0x21d5908c4128f0ca86420168765432100b3c32a19080561d950c8402b0eca8642014,
  0x21d950c8402f0e4c2a086cf6873542102ac339aa108154408d15a1c28204a68d0e4d,
  0x040c91961d2820a46c90ecd8765432100cbc32a19080621d950c84030f0ca8642017,
  0x1e15908c412f0eac84620987856423104c0811a2b43865a0dd49041ab0c6ea4820d5,
  0x1099e14c422ec48f0a62118627483510ac43b2a190806a1d884150c9f0eac8462097,
  0x219c84150ca10eac846209b5346872102e43b2a1908072189c5410da10eca864201b,
  0x1a09c5410da0f0ca864201b2467853108b9323c298846099d20d442b0f0ca864201a,
  0x040c91d5a19020468aed048687210543283c2b2118826cd51a1c840b8f0ca864201c,
  0x21d5908c413cf0ca864201e8765432100f0811a2b3c04de1950c8403b0eca864201d,
  0x0408d159e03c02468acf01e105237486670811aa3b4128408d159e034f0ac846209e,
  0x0414e11c9ab0f0ca8642020876543210103c32a190807e1d950c8403e2048a6ed055,
  0x21d950c8404220468acf0171023456780f8091a2b3c07c408d159e02a204a68ed04e,
  0x0408d15a1c2c2064ae90cca1023456780dbc32a190808a1d950c84044f0ca8642021,
  0x21d950c8404684c0630af1f2460318578f8811a2b4386040c9195e14002648caf0a0,
  0x10d61d8480c602648cb0e9f012345687100099232c3a790d4049da0a0f0ca8642023,
  0x219c84114ca30eca86420255346871203243b2a190809004c91961d4602468ad0e22,
  0x040c91961d4620468ad0e22345876120318819232c3a7c408d15a1c4020648cb0e9e,
  0x040c95d1a194204a68f0c4e68721045328bc32a1908094d51a1c480c8f0ca8642024,
  0x21d5908c413ef0ac84620a08756423105008212b9b435440c9195e13c02648caf09e,
  0x0408d159e04002468acf0201023456780b0811aa3c312840d61d09a30f0ac846209f,
  0x10c145c9a1a0f0ac84620a387564231051abc09832147dd604c190a3e20648cb0e98,
  0x21d5908c414220648caf0971032465784f8099232bc27c408d15a1c2a20a46e8d0ce,
  0x0048d15a1c3e02468ad0e1e1032465784dbc2b2118828a1d5908c4144f0ac84620a1,
  0x14d9205c81c90eac84620a4013246587510091a2b4388cd161d8408c602648cb0ea0,
  0x10d61d8408c620648cb0ea01023456870f8811a2b43878048d159e04b0c4e280a6d1,
  0x0408d159e04ad04e280a6d1356481720723c2b2118829040c91961d4420468ad0e23,
  0x0048d159e04620648cb0e97102345678110091a2b3c088408d159e03020468af0c48,
  0x0408d15a1c2e20648eb0cc81027864352e010bc321a990805e190d4c820468acf023,
  0x081c6118d5c820648caf0a2013246578510819232bc26040c9195e14602648caf0a3,
  0x1e1950c8044848c0630eb1f87654320110c3b2a1900874408d159e03804e308c6ae4,
  0x0048d159e04802648caf0a4876543210133c2b21180a921d5908c0542eb0260c491f,
  0x1e15908c0542af0260c491f87654320112213018c3ac7de1950c80442f0ca864021d,
  0x040914de18aa20468ad0e13102345678120819232bc291e1950c8404d0eac84602a4,
  0x21d950c8044c6ac902e04e45364817027208212b9c3354d51a1c408c8a68d0e20464,
  0x1e1950c8044b0eca86402238765432010fc3b2a190087840d61d8922ef0ca8640226,
  0x00859e14d0c620648cb0ea42071846537234138a01ab461d5908c05450eac84602a0,
  0x1e15908c0544f0ac84602a087654320112bc32a190088de1950c8043ef0ca864021e,
  0x21d950c804410eac846029e201678534318099232c3a9009c61194dc90c4e2806ad1,
  0x0805e1914cc820468ad0e2587564230151c3ab21180a7da1c8410d4a30eca8640222,
  0x219c8410d4a2f0ca8640222786543201103c2b21180a788059e150cc620468ad0e24,
  0x00859e150cc602468ad0e24021786453320091a2b43895e15908c0546f0ac846029f,
  0x10c145ca19a0206b0e8c518435012786280811a2b4386c414e11d8ab020468ad0e1a,
  0x000000000000000000000001035876428b8811a2b43870409e1914cb820648cb0e9b]

/-- Packed 45-bit gangster equivalence witnesses for `pairRep 3`. -/
def wrowWit3 : ℕ := packWords 270 [
  0x215d18c842150ea8c64210a68754321025c2bb2190842a1d590c842150eca8642043,
  0x2191d48c429442086cb0f0c43687521086a31c3a90843590e1d484218d0e8a64204b,
  0x2151d88c418690e6c4a214d846572310a54322b918852921d8c94429b08cea46214a,
  0x161d890c42290cea68420568765342102b1081b22c3c359161c8c4196ca90e4620cb,
  0x16190c9c41b4ad0864e20da31045628765b43a1a90816619d0d4840b10ec86a42058,
  0x219cd14840b10ec68a420585872643108a4339aa10815a1d8d50840ac420c68b0f0d,
  0x214d9c9041ad0a6ec4820d65863427106d2b41a1388368c41518a1d96d0e68a42059,
  0x150da1c840b5086ce4a20d85438672102d321c3928836509840d61e2846c20a90f4d,
  0x118840d61e284c620a90f4d8356724106b41abb1208358d14409a1c97086ec4a20d8,
  0x0d50409a1c97068ec4a20d85346872102d41a3392883614d219c840b4c690e4a20d9,
  0x0d5219c840b70eca86420275431026872ca9a0813439654410d8a1db2a2068c50ed9,
  0x21d59084c23c4210ec6a84b587102643861a2b4390816cd51a1c840b668b0ce4205b,
  0x0a1c40d9519642086aed05a8574621308f43aa31098478840d15da0b50aec842611e,
  0x1440d209d9b10cea6824060876534120301083ac1b242890c41d5a1b446820ead0da,
  0x219d50c840510eca86420287108652346d108229bb416e19d0d4480c50ec86a24062,
  0x219cd14480c50ec68a240625104382766c4339aa0901821d8d50480c0420af06c90a,
  0x21d914c840530eca86420298674532101443b2299080a1c41a148d1b4420a86ed05b,
  0x0918c0615e3c86a0430ce602460318578f13388241ab590d440a19cac4ae20708d4a,
  0x114c40a19cac4ea20708d4a86745321014c33aa19080a4d1840a15e1486a4030ce60,
  0x0d9040a15e148a64030ce602643018578f229810c339809900c615e3c4ec20906ad6,
  0x14d008619cc450e20ac68d95431028672c29a0814339610414e09d9ac8206b04ecd6,
  0x21d950c80452420af068d0a58710246386aa1900c339894d080619cc4a860430ce62,
  0x08419e10d4ac6208d04af4a1305782468f081abc123479040d6099dad0cea8640229,
  0x10414e099dad0ce8a640229876453201149083ac1a34284099e10d4c0240cf086a60,
  0x0409da10d4c0240ed086a602107684352b18832412bd284c1d6091a3c206eb048d1e,
  0x210dd85481c4f0c204a685a5341028762c13a881c3252a1d8d50408c10eca6820460,
  0x219cd50408c10cea68204607861023542dc2a3391882a210d9c5481c50a8ec4620a8,
  0x20d19c5481c508aec4620a8834761520713b408129a16950c40a1d8b04ae2070c94a,
  0x114c40a1d8ac86a2050ec565104382676c2881a4133b61da0408d50b708ace4620a8,
  0x08421d94d0b2a408702cee2502438167712901a40b3b89408d2059dc4a210e84c74d,
  0x1da040950cb4f0c204a865a2871056436c93b082429b5899c41214dac4210ec68a4b,
  0x21d8d14408c50eac842071e2671058436c13b082c21b60c421d509a28a210e846d4d,
  0x21d950c84054a046902ece283476150271081bac1324794d00861d8c44c80630eb1e,
  0x150c0861d8c448c0630eb1e8673451023142bb21081c78409da14d0c42ec04b068e2,
  0x0481da14d0c42ce04b068e2867543210152901a40bb38a10dd85409c4260eb04c91e,
  0x2151d88c0550620c904eb4a4530218763021a810c3b18084150de18b642068af0c5a,
  0x21d90d4408c50ea8c42071e2107685342c0b3902c21b885d881610dc508aec4602a8,
  0x21d914c84054a048702ece283467150271081abc1324794d08061d8c44c86030eb1e,
  0x150c8061d8c448c6030eb1e8674351023142ba31081c784099e14d0c42ec40b068e2,
  0x04819e14d0c42ce40b068e28674532101529021c0bb38a10d9c5409c4260af04c91e,
  0x21519c8c05506208d04eb4a4532018763021a900c3b18084114de18b642086af0c5a,
  0x1c4219490db450e206c8acb2106785342c0b3812c21b885d809610dc508ace4602a8,
  0x0c421d518a284210eca86592107684532b10833c22995961c4090da1ae20d0a486da,
  0x0d9040a1d6150ec8a6402288765432011411a083ac33688419e150cb0420ed0a8658,
  0x04819e150cc4240ed0a86622761058346c3b40811a296c481da114cc0240cf08a660,
  0x0409da114cc0204cf08a66034610287585433a299008a219d50c8045048620eb0cda,
  0x00000000000000000000000102678543310813b42a198899c4160d1b0f0c20468a5b]

/-- Packed 45-bit gangster equivalence witnesses for `pairRep 4`. -/
def wrowWit4 : ℕ := packWords 270 [
  0x219d14c480a4f0a8c6241116875432102942bb1a100c461d590c842230eca8642044,
  0x21d5908c42424210eac871187643510229231bc289044590e1d484222b0e6c804311,
  0x210dd85482c450c2e80a751563841720b243aa3118848961d908c424806248cb0f22,
  0x15e1890c06490aec486032101326457891100c2bb1a444094d2059ec4b08ec462128,
  0x1521c98c06500a47082ed62834716502b11340a381ad4615d098c0644a6d028e0564,
  0x09c120594ec90ec68a40266301624578924339aa10819881d0618d6c8420d0ea8652,
  0x1d89610c4250ec3086a4162761520843b138b28141a58a1d8d50840d4620c84b0f24,
  0x190961cc4249082ac6e4164246031587911a40128b3d8918a1d4c4244c850ea62121,
  0x20514d9c0ac84c8026af122384052176b138b41a28158a1d484190e222e850c0a751,
  0x215c8058d22228e4d006b516245783019221342b980c8989215cc0642e4ca9060328,
  0x0d5219c840cca40ec3087623458762013320c103b1ad91409c5a0d2c46a90ec4206a,
  0x1e159084c244240f0a8c711687210543293211882c3c91890c055e2489024e0ca764,
  0x21519c84c25060284d0af22857462130923c2a3109848594d2049c2c904ce28a0751,
  0x1a1d4d0480cc0624c8eb124027148365b2090433a299488150e185ec4906ce24a162,
  0x19c494120ec4f0ca682406a176052384b1390420ab1d904c118a15e48f0c86a04266,
  0x18a105cc16a26ac3080e56458726403190bac132018c9040d891d6244042b0e6c911,
  0x19c520c942c4ce50a826128458276031941c20bb02958940a0d1c5ac4b0e48c06322,
  0x120594c9c2c88c50ae26124714826503a8a1c102b0bd89189e144c242c84f0a26122,
  0x10d5e18084cc29004e6cb64534786120350290bb1c2589e1448118e2284c6030af22,
  0x219c48114ca5082e40ac7645346871203323109842bc909900c5d62484a0ce290762,
  0x0991d600c6484ec8b006328184356072b2312081bac4885d8e1014ac5068a04e2d62,
  0x009459cd22c4420c870eb11587021364889232c3818c8899161c0c64282ec5060b51,
  0x0a1814c5d2a2b0e620c85240315872469143a98832148610d481d86c4b08620ec528,
  0x21504c19ca509064a0ce362205617438b1090231bc2c461d4c4118a44ac6e4108364,
  0x1e144c118a430ae2608c52430185742691329938240d9209940dc52a2f0a260c8522,
  0x2149d058c1890c4a60e8351471682350a8ba0c31298545a091c4d42a30c4e82a6151,
  0x0d9452009ec8eb0c4820722530862741a8c20b9832934a105949cc1a4ca5082e60d2,
  0x20c9945d01cd064ea2c80ea265184073693ac081b12488919e1404e4848c026f0b24,
  0x109a1d440e4884c2070eb245782640139131aa0c103d90d9409c522c9064e80ca2e6,
  0x15e004c99244704ac28e0e638247056173312c0a381b48e095c5181d4c6a40e83164,
  0x01c8d58612c8026f0a48d24167348025b130ba1c102d8950dda0408d42050ec86a52,
  0x1e1491804e4802648cf0b24103875426923b4009229999c094da052c8cf0204a8666,
  0x1d460c9901d4ca3064e80e6184265073690139b28a4590520d9409ec8c48eb020722,
  0x19084c1e16443080e46ad64130642785910390c21ab59040dd6189244e81064ca2e6,
  0x1d600c499248ae28c0704ea7046158237330ab82411b986101cc995a4062eb04c924,
  0x1945d020c9ccd0e240a686642675810390a29bb40091995e091804e42cf0a8620466,
  0x21d509840e4820684d0eb2430185762490a382b09c139a1d950c84056c2b046e08e6,
  0x2051895c0da48e0704ac2e657138246075009abc1324889915e004e44830c6a40f64,
  0x09195e004e42a86cf02046675842610390bb422980919881d8d5062c8ac27048e0e6,
  0x219c840d50ccac28e0704e6823615704733c32298900add019460c9cd0ae602c4921,
  0x1d459020c9d4af0602c49244623108759140a38129b590c4118a1d644e05028a6d64,
  0x0c41611d8a502ce04a691623015786249240a381b12b4a08dc11855cce09046c2ae6,
  0x0c421d518a446210eac8521720563841b20299430ba54590c8421d622a41086ec362,
  0x118c481e16222610a8ce528250483671b130b902a1c588c4161d90a48b0e06248d22,
  0x09c194d206c8a0704ce2951130785462908983c2b214884c215d18a490ae60284d22,
  0x1e180850d4cca6ce0502964876102435291a40b3812d890e185c816c4ed0a862046a,
  0x00000000000000000000000876201345331ab0390c25921d440d09a48f0a02648d24]

/-- Selector for the 5 packed gangster witness tables `wrowWit0..wrowWit4`. -/
def wrowWitTable (c : Fin 5) : ℕ :=
  match c with
  | ⟨0, _⟩ => wrowWit0
  | ⟨1, _⟩ => wrowWit1
  | ⟨2, _⟩ => wrowWit2
  | ⟨3, _⟩ => wrowWit3
  | ⟨4, _⟩ => wrowWit4

private def permTarget (piIdx a b c : ℕ) : ℕ × ℕ × ℕ :=
  match piIdx with
  | 0 => (a, b, c)
  | 1 => (a, c, b)
  | 2 => (b, a, c)
  | 3 => (b, c, a)
  | 4 => (c, a, b)
  | _ => (c, b, a)

private lemma bandWeight_permTarget (piIdx : ℕ) (a b c : Fin 280) :
    let t := permTarget piIdx a.val b.val c.val
    ∀ (ha : t.1 < 280) (hb : t.2.1 < 280) (hc : t.2.2 < 280),
      bandWeight ⟨t.1, ha⟩ ⟨t.2.1, hb⟩ ⟨t.2.2, hc⟩ = bandWeight a b c := by
  dsimp only
  rcases piIdx with _ | _ | _ | _ | _ | _ <;> intro ha hb hc <;> dsimp only [permTarget]
  · rfl
  · exact bandWeight_swap12 a b c
  · exact bandWeight_swap01 a b c
  · rw [bandWeight_swap12, bandWeight_swap01]; rfl
  · rw [bandWeight_swap01, bandWeight_swap12]; rfl
  · rw [bandWeight_swap01, bandWeight_swap12, bandWeight_swap01]; rfl

private lemma permTarget_lt (piIdx a b c : ℕ) (ha : a < 280) (hb : b < 280) (hc : c < 280) :
    (permTarget piIdx a b c).1 < 280 ∧ (permTarget piIdx a b c).2.1 < 280 ∧
      (permTarget piIdx a b c).2.2 < 280 := by
  rcases piIdx with _ | _ | _ | _ | _ | _
  · exact ⟨ha, hb, hc⟩
  · exact ⟨ha, hc, hb⟩
  · exact ⟨hb, ha, hc⟩
  · exact ⟨hb, hc, ha⟩
  · exact ⟨hc, ha, hb⟩
  · exact ⟨hc, hb, ha⟩

private def checkWrowEntry (c : Fin 5) (p : ℕ) : Bool :=
  if Nat.ble 280 p then true else
    let w := (wrowWitTable c >>> (45 * p)) % 35184372088832
    let k := w % 64
    let piIdx := (w >>> 6) % 8
    let gc := w >>> 9
    let t := permTarget piIdx 0 (pairRep c).val p
    Nat.blt k 44 && validPerm9Code gc &&
      Nat.beq (actPartFast gc 0) t.1 &&
      Nat.beq (actPartFast gc (gangAVal k)) t.2.1 &&
      Nat.beq (actPartFast gc (gangBVal k)) t.2.2 &&
      Nat.beq (get8 (wrowTable c) p) (gangW k)

private lemma checkWrow_0 : checkPow2 (checkWrowEntry 0) 9 0 = true := rfl

private lemma checkWrow_1 : checkPow2 (checkWrowEntry 1) 9 0 = true := rfl

private lemma checkWrow_2 : checkPow2 (checkWrowEntry 2) 9 0 = true := rfl

private lemma checkWrow_3 : checkPow2 (checkWrowEntry 3) 9 0 = true := rfl

private lemma checkWrow_4 : checkPow2 (checkWrowEntry 4) 9 0 = true := rfl

/-- Exact band-weight table theorem: for every canonical pair representative `c : Fin 5` and every
partition `p : Fin 280`, `bandWeight 0 (pairRep c) p = 12 * get8 (wrowTable c) p.val`. -/
theorem bandWeight_pairRep (c : Fin 5) (p : Fin 280) :
    bandWeight 0 (pairRep c) p = 12 * get8 (wrowTable c) p.val := by
  have hchk : checkWrowEntry c p.val = true := by
    fin_cases c
    · exact forall_of_checkPow2 checkWrow_0 p.val (Nat.zero_le _)
        (Nat.lt_of_lt_of_le p.isLt (by decide))
    · exact forall_of_checkPow2 checkWrow_1 p.val (Nat.zero_le _)
        (Nat.lt_of_lt_of_le p.isLt (by decide))
    · exact forall_of_checkPow2 checkWrow_2 p.val (Nat.zero_le _)
        (Nat.lt_of_lt_of_le p.isLt (by decide))
    · exact forall_of_checkPow2 checkWrow_3 p.val (Nat.zero_le _)
        (Nat.lt_of_lt_of_le p.isLt (by decide))
    · exact forall_of_checkPow2 checkWrow_4 p.val (Nat.zero_le _)
        (Nat.lt_of_lt_of_le p.isLt (by decide))
  have hble : Nat.ble 280 p.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact Nat.not_le.mpr p.isLt
  simp only [checkWrowEntry, hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Nat.blt_eq, Nat.beq_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hklt, hval⟩, h0⟩, h1⟩, h2⟩, hw⟩ := hchk
  let w := (wrowWitTable c >>> (45 * p.val)) % 35184372088832
  let k : Fin 44 := ⟨w % 64, hklt⟩
  let piIdx := (w >>> 6) % 8
  let gc := w >>> 9
  let t := permTarget piIdx 0 (pairRep c).val p.val
  have htlt : t.1 < 280 ∧ t.2.1 < 280 ∧ t.2.2 < 280 :=
    permTarget_lt piIdx 0 (pairRep c).val p.val (by decide) (pairRep c).isLt p.isLt
  have hact0 : actPart (perm9OfCode gc) 0 = ⟨t.1, htlt.1⟩ :=
    actPart_perm9OfCode_eq hval h0
  have hact1 : actPart (perm9OfCode gc) ⟨gangAVal k.val, (gang_spec k).1⟩ = ⟨t.2.1, htlt.2.1⟩ :=
    actPart_perm9OfCode_eq hval h1
  have hact2 : actPart (perm9OfCode gc) ⟨gangBVal k.val, (gang_spec k).2.1⟩ = ⟨t.2.2, htlt.2.2⟩ :=
    actPart_perm9OfCode_eq hval h2
  calc bandWeight 0 (pairRep c) p
      = bandWeight ⟨t.1, htlt.1⟩ ⟨t.2.1, htlt.2.1⟩ ⟨t.2.2, htlt.2.2⟩ :=
        (bandWeight_permTarget piIdx 0 (pairRep c) p htlt.1 htlt.2.1 htlt.2.2).symm
    _ = bandWeight (actPart (perm9OfCode gc) 0)
          (actPart (perm9OfCode gc) ⟨gangAVal k.val, (gang_spec k).1⟩)
          (actPart (perm9OfCode gc) ⟨gangBVal k.val, (gang_spec k).2.1⟩) := by
        rw [hact0, hact1, hact2]
    _ = bandWeight 0 ⟨gangAVal k.val, (gang_spec k).1⟩ ⟨gangBVal k.val, (gang_spec k).2.1⟩ :=
        bandWeight_actPart _ _ _ _
    _ = 12 * gangW k.val := bandWeight_gang k
    _ = 12 * get8 (wrowTable c) p.val := by rw [hw]

end GangstersAndWrow

section FastOrbitEvaluator

/-- Recursively build a packed 8-bit lookup table of `2 ^ k` entries starting at `lo` for
`p ↦ get8 row (actPartFast ginvCode p)`. -/
def buildRange (row ginvCode : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if Nat.ble 280 lo then 0 else get8 row (actPartFast ginvCode lo)
  | k + 1, lo =>
    if Nat.ble 280 lo then 0
    else
      let half := 1 <<< k
      buildRange row ginvCode k lo + (buildRange row ginvCode k (lo + half) <<< (8 * half))

/-- Build the 280-byte packed band-weight lookup table `p ↦ get8 row (actPartFast ginvCode p)`. -/
def buildTbl (row ginvCode : ℕ) : ℕ :=
  buildRange row ginvCode 9 0

private lemma buildRange_lt (row ginvCode : ℕ) :
    ∀ k lo, buildRange row ginvCode k lo < 2 ^ (8 * 2 ^ k)
  | 0, lo => by
    unfold buildRange
    by_cases h : Nat.ble 280 lo = true
    · simp [h]
    · simp only [h, get8_def]
      exact Nat.mod_lt _ (by decide)
  | k + 1, lo => by
    unfold buildRange
    by_cases h : Nat.ble 280 lo = true
    · simp only [h, ↓reduceIte]; exact Nat.two_pow_pos _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have h1 := buildRange_lt row ginvCode k lo
      have h2 := buildRange_lt row ginvCode k (lo + (1 <<< k))
      have hsh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hsh] at h2
      rw [hsh, Nat.shiftLeft_eq]
      have hexp : 2 ^ (8 * 2 ^ (k + 1)) = 2 ^ (8 * 2 ^ k) * 2 ^ (8 * 2 ^ k) := by
        rw [← pow_add]; congr 1; ring
      rw [hexp]
      calc buildRange row ginvCode k lo +
              buildRange row ginvCode k (lo + 2 ^ k) * 2 ^ (8 * 2 ^ k)
          < 2 ^ (8 * 2 ^ k) + buildRange row ginvCode k (lo + 2 ^ k) * 2 ^ (8 * 2 ^ k) :=
            Nat.add_lt_add_right h1 _
        _ = (buildRange row ginvCode k (lo + 2 ^ k) + 1) * 2 ^ (8 * 2 ^ k) := by ring
        _ ≤ 2 ^ (8 * 2 ^ k) * 2 ^ (8 * 2 ^ k) := Nat.mul_le_mul_right _ h2

private lemma buildRange_get8 (row ginvCode : ℕ) :
    ∀ k lo p, lo ≤ p → p < lo + 2 ^ k → p < 280 →
      get8 (buildRange row ginvCode k lo) (p - lo) = get8 row (actPartFast ginvCode p)
  | 0, lo, p, hlo, hhi, hlt => by
    have hp : p = lo := by omega
    subst hp
    have hble : Nat.ble 280 p = false := by
      simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    simp only [buildRange, hble, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, get8_def,
      Nat.mul_zero, Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  | k + 1, lo, p, hlo, hhi, hlt => by
    have hble : Nat.ble 280 lo = false := by
      simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    have hsh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    simp only [buildRange, hble, Bool.false_eq_true, ↓reduceIte, hsh]
    set a := buildRange row ginvCode k lo
    set b := buildRange row ginvCode k (lo + 2 ^ k)
    have ha : a < 2 ^ (8 * 2 ^ k) := buildRange_lt row ginvCode k lo
    by_cases hmid : p < lo + 2 ^ k
    · have hih := buildRange_get8 row ginvCode k lo p hlo hmid hlt
      rw [← hih, get8_def, get8_def, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow]
      have hd : 8 * (p - lo) + 8 ≤ 8 * 2 ^ k := by omega
      have hpow : 2 ^ (8 * 2 ^ k) =
          2 ^ (8 * (p - lo)) * (256 * 2 ^ (8 * 2 ^ k - (8 * (p - lo) + 8))) := by
        have h256 : (256 : ℕ) = 2 ^ 8 := by decide
        rw [h256, ← pow_add, ← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc, mul_comm b (2 ^ (8 * (p - lo))), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), mul_left_comm b 256,
        Nat.add_mul_mod_self_left]
    · have hih := buildRange_get8 row ginvCode k (lo + 2 ^ k) p (by omega)
        (by rw [pow_succ] at hhi; omega) hlt
      rw [← hih, get8_def, get8_def, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow]
      have hsub : 8 * (p - lo) = 8 * 2 ^ k + 8 * (p - (lo + 2 ^ k)) := by omega
      rw [hsub, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, zero_add]

/-- Every entry `p : Fin 280` of `Matrix.buildTbl row ginvCode` equals
`get8 row (actPartFast ginvCode p.val)`. -/
lemma buildTbl_get8 (row ginvCode : ℕ) (p : Fin 280) :
    get8 (buildTbl row ginvCode) p.val = get8 row (actPartFast ginvCode p.val) := by
  simpa [buildTbl] using buildRange_get8 row ginvCode 9 0 p.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le p.isLt (by decide)) p.isLt

/-- Pure stack sum `∑ a < 280, u a * v a * w a` over packed 280-byte tables `u, v, w`. -/
def sumPure280 (u v w : ℕ) : ℕ :=
  sumPow2 (fun a ↦ if Nat.ble 280 a then 0 else get8 u a * get8 v a * get8 w a) 9 0

/-- 6-permutation mixed term for one sorted triple `(a, x, y)`. -/
def term3 (u v w a x y : ℕ) : ℕ :=
  let ua := get8 u a; let ux := get8 u x; let uy := get8 u y
  let va := get8 v a; let vx := get8 v x; let vy := get8 v y
  let wa := get8 w a; let wx := get8 w x; let wy := get8 w y
  ua * (vx * wy + vy * wx) + ux * (va * wy + vy * wa) + uy * (va * wx + vx * wa)

/-- Sum of `Matrix.term3` over all 8 packed 30-bit triples in a 240-bit leaf `word`. -/
def sum8 (u v w word : ℕ) : ℕ :=
  let c0 := word % 1073741824; let w1 := word >>> 30
  let c1 := w1 % 1073741824; let w2 := w1 >>> 30
  let c2 := w2 % 1073741824; let w3 := w2 >>> 30
  let c3 := w3 % 1073741824; let w4 := w3 >>> 30
  let c4 := w4 % 1073741824; let w5 := w4 >>> 30
  let c5 := w5 % 1073741824; let w6 := w5 >>> 30
  let c6 := w6 % 1073741824; let c7 := w6 >>> 30
  term3 u v w (c0 % 1024) ((c0 >>> 10) % 1024) (c0 >>> 20) +
  term3 u v w (c1 % 1024) ((c1 >>> 10) % 1024) (c1 >>> 20) +
  term3 u v w (c2 % 1024) ((c2 >>> 10) % 1024) (c2 >>> 20) +
  term3 u v w (c3 % 1024) ((c3 >>> 10) % 1024) (c3 >>> 20) +
  term3 u v w (c4 % 1024) ((c4 >>> 10) % 1024) (c4 >>> 20) +
  term3 u v w (c5 % 1024) ((c5 >>> 10) % 1024) (c5 >>> 20) +
  term3 u v w (c6 % 1024) ((c6 >>> 10) % 1024) (c6 >>> 20) +
  term3 u v w (c7 % 1024) ((c7 >>> 10) % 1024) (c7 >>> 20)

/-- Sum of `Matrix.term3` over all triples in a `Matrix.CTree`. -/
def sumTree (u v w : ℕ) : CTree → ℕ
  | .leaf word => sum8 u v w word
  | .node l r => sumTree u v w l + sumTree u v w r

/-- Leaf evaluation of `Matrix.sumTree`. -/
@[simp]
lemma sumTree_leaf (u v w word : ℕ) : sumTree u v w (.leaf word) = sum8 u v w word := rfl

/-- Node evaluation of `Matrix.sumTree`. -/
@[simp]
lemma sumTree_node (u v w : ℕ) (l r : CTree) :
    sumTree u v w (.node l r) = sumTree u v w l + sumTree u v w r := rfl

/-- Kernel-native orbit evaluation returning `innerSum s₀ s₁ / 1728`. -/
def evalOrbitFast (c0 : Fin 5) (g0 : ℕ) (c1 : Fin 5) (g1 : ℕ) (c2 : Fin 5) (g2 : ℕ) : ℕ :=
  let u := buildTbl (wrowTable c0) g0
  let v := buildTbl (wrowTable c1) g1
  let w := buildTbl (wrowTable c2) g2
  12 * sumPure280 u v w + 6 * sumTree u v w triTree

private def checkTriBounds (tr : CTree) : Bool :=
  match tr with
  | .leaf w =>
    let w1 := w >>> 30; let w2 := w1 >>> 30; let w3 := w2 >>> 30
    let w4 := w3 >>> 30; let w5 := w4 >>> 30; let w6 := w5 >>> 30; let w7 := w6 >>> 30
    let ok (c : ℕ) :=
      let a := c % 1024; let x := (c >>> 10) % 1024; let y := c >>> 20
      Nat.blt a 280 && Nat.blt x 280 && Nat.blt y 280
    ok (w % 1073741824) && ok (w1 % 1073741824) && ok (w2 % 1073741824) &&
    ok (w3 % 1073741824) && ok (w4 % 1073741824) && ok (w5 % 1073741824) &&
    ok (w6 % 1073741824) && ok w7
  | .node l r => checkTriBounds l && checkTriBounds r

private lemma term3_unpackTriFin (u v w code : ℕ)
    (ha : code % 1024 < 280) (hx : (code >>> 10) % 1024 < 280) (hy : code >>> 20 < 280) :
    term3 u v w (code % 1024) ((code >>> 10) % 1024) (code >>> 20) =
      let s := unpackTriFin code
      get8 u s.1.val * (get8 v s.2.1.val * get8 w s.2.2.val +
        get8 v s.2.2.val * get8 w s.2.1.val) +
      get8 u s.2.1.val * (get8 v s.1.val * get8 w s.2.2.val +
        get8 v s.2.2.val * get8 w s.1.val) +
      get8 u s.2.2.val * (get8 v s.1.val * get8 w s.2.1.val +
        get8 v s.2.1.val * get8 w s.1.val) := by
  obtain ⟨h1, h2, h3⟩ := unpackTriFin_vals_of_lt ha hx hy
  simp only [h1, h2, h3, term3]

private lemma sumTree_eq_list_sum (u v w : ℕ) (tr : CTree) (h : checkTriBounds tr = true) :
    sumTree u v w tr =
      (tr.triples.map fun s ↦
        get8 u s.1.val * (get8 v s.2.1.val * get8 w s.2.2.val +
          get8 v s.2.2.val * get8 w s.2.1.val) +
        get8 u s.2.1.val * (get8 v s.1.val * get8 w s.2.2.val +
          get8 v s.2.2.val * get8 w s.1.val) +
        get8 u s.2.2.val * (get8 v s.1.val * get8 w s.2.1.val +
          get8 v s.2.1.val * get8 w s.1.val)).sum := by
  induction tr with
  | leaf word =>
    simp only [checkTriBounds, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, hx0⟩, hy0⟩, ⟨⟨ha1, hx1⟩, hy1⟩⟩, ⟨⟨ha2, hx2⟩, hy2⟩⟩,
      ⟨⟨ha3, hx3⟩, hy3⟩⟩, ⟨⟨ha4, hx4⟩, hy4⟩⟩, ⟨⟨ha5, hx5⟩, hy5⟩⟩,
      ⟨⟨ha6, hx6⟩, hy6⟩⟩, ⟨⟨ha7, hx7⟩, hy7⟩⟩ := h
    simp only [sumTree_leaf, sum8, CTree.triples_leaf, leafTriples_def, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [term3_unpackTriFin u v w _ ha0 hx0 hy0, term3_unpackTriFin u v w _ ha1 hx1 hy1,
      term3_unpackTriFin u v w _ ha2 hx2 hy2, term3_unpackTriFin u v w _ ha3 hx3 hy3,
      term3_unpackTriFin u v w _ ha4 hx4 hy4, term3_unpackTriFin u v w _ ha5 hx5 hy5,
      term3_unpackTriFin u v w _ ha6 hx6 hy6, term3_unpackTriFin u v w _ ha7 hx7 hy7]
    ring
  | node l r ihl ihr =>
    simp only [checkTriBounds, Bool.and_eq_true] at h
    simp only [sumTree_node, CTree.triples_node, List.map_append, List.sum_append, ihl h.1, ihr h.2]

private lemma triTree_bounds_ok : checkTriBounds triTree = true := rfl

/-- Master soundness theorem for kernel-native orbit evaluation: given valid witness codes mapping
each of the 3 band pairs `(s₀_i, s₁_i)` to `(0, pairRep c_i)` and matching `evalOrbitFast`,
conclude `innerSum s₀ s₁ = 1728 * val`. -/
theorem innerSum_eq_evalOrbitFast {s₀ s₁ : Fin 280 × Fin 280 × Fin 280}
    (c0 : Fin 5) (g0 : ℕ) (c1 : Fin 5) (g1 : ℕ) (c2 : Fin 5) (g2 : ℕ) (val : ℕ)
    (hcheck :
      (validPerm9Code g0 && validPerm9Code g1 && validPerm9Code g2 &&
       Nat.beq (actPartFast g0 s₀.1.val) 0 &&
       Nat.beq (actPartFast g0 s₁.1.val) (pairRep c0).val &&
       Nat.beq (actPartFast g1 s₀.2.1.val) 0 &&
       Nat.beq (actPartFast g1 s₁.2.1.val) (pairRep c1).val &&
       Nat.beq (actPartFast g2 s₀.2.2.val) 0 &&
       Nat.beq (actPartFast g2 s₁.2.2.val) (pairRep c2).val &&
       Nat.beq (evalOrbitFast c0 g0 c1 g1 c2 g2) val) = true) :
    innerSum s₀ s₁ = 1728 * val := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, ha0⟩, hb0⟩, ha1⟩, hb1⟩, ha2⟩, hb2⟩, heval⟩ := hcheck
  let u := buildTbl (wrowTable c0) g0
  let v := buildTbl (wrowTable c1) g1
  let w := buildTbl (wrowTable c2) g2
  have hbw0 : ∀ p : Fin 280, bandWeight s₀.1 s₁.1 p = 12 * get8 u p.val := fun p ↦ by
    rw [← bandWeight_actPart (perm9OfCode g0),
      actPart_perm9OfCode_eq (q := 0) hv0 ha0,
      actPart_perm9OfCode_eq hv0 hb0, bandWeight_pairRep,
      actPart_perm9OfCode_val hv0 p, ← buildTbl_get8 (wrowTable c0) g0 p]
  have hbw1 : ∀ p : Fin 280, bandWeight s₀.2.1 s₁.2.1 p = 12 * get8 v p.val := fun p ↦ by
    rw [← bandWeight_actPart (perm9OfCode g1),
      actPart_perm9OfCode_eq (q := 0) hv1 ha1,
      actPart_perm9OfCode_eq hv1 hb1, bandWeight_pairRep,
      actPart_perm9OfCode_val hv1 p, ← buildTbl_get8 (wrowTable c1) g1 p]
  have hbw2 : ∀ p : Fin 280, bandWeight s₀.2.2 s₁.2.2 p = 12 * get8 w p.val := fun p ↦ by
    rw [← bandWeight_actPart (perm9OfCode g2),
      actPart_perm9OfCode_eq (q := 0) hv2 ha2,
      actPart_perm9OfCode_eq hv2 hb2, bandWeight_pairRep,
      actPart_perm9OfCode_val hv2 p, ← buildTbl_get8 (wrowTable c2) g2 p]
  rw [innerSum_def]
  have hfac : ∀ a b c : Fin 280,
      stackMult a b c * bandWeight s₀.1 s₁.1 a * bandWeight s₀.2.1 s₁.2.1 b *
        bandWeight s₀.2.2 s₁.2.2 c =
        1728 * (stackMult a b c * get8 u a.val * get8 v b.val * get8 w c.val) := fun a b c ↦ by
    rw [hbw0 a, hbw1 b, hbw2 c]; ring
  simp_rw [hfac, ← Finset.mul_sum]
  rw [sum_stackMult_triTree (fun a ↦ get8 u a.val) (fun b ↦ get8 v b.val) (fun c ↦ get8 w c.val)]
  rw [← heval]
  unfold evalOrbitFast
  refine congrArg (1728 * ·) ?_
  refine congrArg₂ (· + ·) (congrArg (12 * ·) ?_) (congrArg (6 * ·) ?_)
  · rw [sum_fin_eq_sumPow2 (N := 280) (d := 9) _ (by decide)]
    unfold sumPure280
    refine congrArg (fun f ↦ sumPow2 f 9 0) (funext fun a ↦ ?_)
    by_cases ha : a < 280
    · have hble : Nat.ble 280 a = false := by
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      simp only [ha, dite_true, hble, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hble : Nat.ble 280 a = true := by simp only [Nat.ble_eq]; omega
      simp only [ha, dite_false, hble, ↓reduceIte]
  · exact (sumTree_eq_list_sum u v w triTree triTree_bounds_ok).symm

end FastOrbitEvaluator

end Matrix

