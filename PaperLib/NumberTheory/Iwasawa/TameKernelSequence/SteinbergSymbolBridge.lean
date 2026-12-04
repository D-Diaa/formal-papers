module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Steinberg Symbols in Algebraic $K_2$ and Vanishing of Milnor $K_2$ of Finite Fields

Following Milnor (*Introduction to Algebraic K-Theory*, 1971, §§8–9 and Corollary 9.9) and
Bass–Tate (*The Milnor ring of a global field*, LNM 342, 1973), this module establishes two
foundational pillars of classical algebraic $K_2$:

1. **Steinberg's Theorem for Finite Fields**: for every finite field `K`, every degree-`2` Milnor
   symbol `{a, b}` in `TauCeti.MilnorKGroup K 2` vanishes (`milnorSymbolTwo_eq_zero_of_finite`),
   `TauCeti.MilnorKGroup K 2` is trivial (`subsingleton_milnorKGroup_two_of_finite`), and its
   cardinality is `1` (`natCard_milnorKGroup_two_of_finite`), in sharp contrast with `ℚ` where
   `milnorSymbolTwo ℚ (-1) (-1) ≠ 0` (`milnorSymbolTwo_rat_neg_one_ne_zero`).
2. **Milnor's Weyl and Diagonal Steinberg Elements & Comparison Homomorphism**: for any associative
   unital ring `R`, distinct indices `i ≠ j` in `ℕ`, and unit `u : Rˣ`, we construct the Weyl
   element `weylElem R hij u` and diagonal element `diagElem R hij u` in
   `PaperLib.Algebra.KTheory.SteinbergGroup R`,
   establish their root-conjugation calculus and stabilized diagonal matrix image under
   `PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R`, construct Milnor's symbol
   `steinbergK2Symbol R u v` in
   `PaperLib.Algebra.KTheory.AlgebraicK2 R` over any commutative ring `R`, identify it with the
   commutator
   `⁅diagElem R (0 ≠ 1) u, diagElem R (0 ≠ 2) v⁆`, prove bimultiplicativity and the Steinberg
   identity `u + v = 1 → steinbergK2Symbol R u v = 1`, and lift over any field `F` to the
   functorial Milnor–Matsumoto comparison homomorphism
   `milnorToAlgebraicK2Hom F : TauCeti.MilnorKGroup F 2 →+ Additive
   (PaperLib.Algebra.KTheory.AlgebraicK2 F)`.

## Main declarations

* `KTheory.SteinbergSymbolBridge.milnorKTwo_hom_ext`: symbol-generation extensionality for additive
  homomorphisms out of `TauCeti.MilnorKGroup F 2`.
* `KTheory.SteinbergSymbolBridge.exists_nonSquare_one_sub_nonSquare`,
  `KTheory.SteinbergSymbolBridge.milnorSymbolTwo_eq_zero_of_finite`,
  `KTheory.SteinbergSymbolBridge.subsingleton_milnorKGroup_two_of_finite`,
  `KTheory.SteinbergSymbolBridge.natCard_milnorKGroup_two_of_finite`,
  `KTheory.SteinbergSymbolBridge.milnorSymbolTwo_rat_neg_one_ne_zero`,
  `KTheory.SteinbergSymbolBridge.nontrivial_milnorKGroup_rat_two`: Steinberg's finite-field
  vanishing theorem for $K_2^{\mathrm{M}}(K)$ and infinite-field sharpness over `ℚ`.
* `KTheory.SteinbergSymbolBridge.weylElem`, `KTheory.SteinbergSymbolBridge.diagElem`,
  `KTheory.SteinbergSymbolBridge.toStableGL_diagElem_of_lt`,
  `KTheory.SteinbergSymbolBridge.toStableGL_diagElem`: Weyl and diagonal Steinberg elements,
  conjugation identities on elementary generators, and stabilized diagonal `GL` image.
* `KTheory.SteinbergSymbolBridge.steinbergK2Symbol`,
  `KTheory.SteinbergSymbolBridge.coe_steinbergK2Symbol_eq_commutator`,
  `KTheory.SteinbergSymbolBridge.steinbergK2Symbol_mul_left`,
  `KTheory.SteinbergSymbolBridge.steinbergK2Symbol_mul_right`,
  `KTheory.SteinbergSymbolBridge.steinbergK2Symbol_eq_one_of_add_eq_one`,
  `KTheory.SteinbergSymbolBridge.isSteinbergSymbol_steinbergK2Symbol`: Milnor's Steinberg symbol in
  `PaperLib.Algebra.KTheory.AlgebraicK2 R`, commutator formula, bimultiplicativity, and Steinberg
  relation.
* `KTheory.SteinbergSymbolBridge.milnorToAlgebraicK2Hom`,
  `KTheory.SteinbergSymbolBridge.milnorKTwoMap`,
  `KTheory.SteinbergSymbolBridge.milnorToAlgebraicK2Hom_comp_milnorKTwoMap`,
  `KTheory.SteinbergSymbolBridge.milnorToAlgebraicK2Hom_eq_zero_of_finite`: the Milnor–Matsumoto
  comparison homomorphism, field functoriality, and triviality on finite fields.
-/

public section

open PaperLib.Algebra.KTheory

open scoped commutatorElement

namespace PaperLib.NumberTheory.Iwasawa.TameKernelSequence.SteinbergSymbolBridge

/-! ### Extensionality on `MilnorKGroup F 2` and Vanishing over Finite Fields -/

section FiniteFieldVanishing

/-- Two additive group homomorphisms out of `TauCeti.MilnorKGroup F 2` are equal whenever they
agree on every degree-`2` Milnor symbol `TauCeti.milnorSymbolTwo F a b`. -/
theorem milnorKTwo_hom_ext {F B : Type*} [Field F] [AddCommGroup B]
    {f g : TauCeti.MilnorKGroup F 2 →+ B}
    (h : ∀ a b : Fˣ, f (TauCeti.milnorSymbolTwo F a b) = g (TauCeti.milnorSymbolTwo F a b)) :
    f = g := by
  let toAddMul : B →+ Additive (Multiplicative B) :=
    { toFun := fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)
      map_zero' := rfl
      map_add' := fun x y ↦ by rw [ofAdd_add, ofMul_mul] }
  have hcomp : toAddMul.comp f = toAddMul.comp g := by
    apply (TauCeti.milnorKTwoHomEquiv F (Multiplicative B)).injective
    refine Subtype.ext (funext fun a ↦ funext fun b ↦ ?_)
    rw [TauCeti.milnorKTwoHomEquiv_apply, TauCeti.milnorKTwoHomEquiv_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact congrArg (fun y ↦ Additive.toMul (toAddMul y)) (h a b)
  ext x
  exact Multiplicative.ofAdd.injective (Additive.ofMul.injective (DFunLike.congr_fun hcomp x))

private lemma milnorSymbolTwo_zpow_zpow (F : Type*) [Field F] (g : Fˣ) (a b : ℤ) :
    TauCeti.milnorSymbolTwo F (g ^ a) (g ^ b) = (a * b) • TauCeti.milnorSymbolTwo F g g := by
  have hs := TauCeti.isSteinbergSymbol_milnorSymbolTwo F
  apply Multiplicative.ofAdd.injective
  calc
    Multiplicative.ofAdd (TauCeti.milnorSymbolTwo F (g ^ a) (g ^ b))
      = (Multiplicative.ofAdd (TauCeti.milnorSymbolTwo F g (g ^ b))) ^ a :=
        hs.map_zpow_left g (g ^ b) a
    _ = ((Multiplicative.ofAdd (TauCeti.milnorSymbolTwo F g g)) ^ b) ^ a := by
        rw [hs.map_zpow_right g g b]
    _ = (Multiplicative.ofAdd (TauCeti.milnorSymbolTwo F g g)) ^ (a * b) := by
        rw [← zpow_mul, mul_comm b a]
    _ = Multiplicative.ofAdd ((a * b) • TauCeti.milnorSymbolTwo F g g) :=
        (ofAdd_zsmul (a * b) (TauCeti.milnorSymbolTwo F g g)).symm

private lemma two_zsmul_milnorSymbolTwo_self (F : Type*) [Field F] (g : Fˣ) :
    (2 : ℤ) • TauCeti.milnorSymbolTwo F g g = 0 := by
  rw [two_zsmul]
  exact TauCeti.milnorSymbolTwo_add_swap F g g

private lemma eq_zero_of_two_zsmul_eq_zero_of_odd {A : Type*} [AddCommGroup A] {x : A}
    (h2 : (2 : ℤ) • x = 0) {n : ℤ} (hn : Odd n) (hnx : n • x = 0) : x = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [add_zsmul, one_zsmul, mul_comm (2 : ℤ) k, mul_zsmul, h2, smul_zero, zero_add] at hnx
  exact hnx

private lemma odd_of_not_isSquare_zpow {G : Type*} [CommGroup G] {g : G} {a : ℤ}
    (hnsq : ¬ IsSquare (g ^ a)) : Odd a := by
  refine (Int.even_or_odd a).resolve_left fun hev ↦ hnsq ?_
  obtain ⟨k, rfl⟩ := hev
  exact ⟨g ^ k, zpow_add g k k⟩

private lemma exists_nonSquare_pair_of_fintype (K : Type*) [Field K] [Finite K] [Fintype Kˣ]
    (heven : Even (Fintype.card Kˣ)) :
    ∃ (u : Kˣ) (hu : (1 : K) - u ≠ 0),
      ¬ IsSquare u ∧ ¬ IsSquare (Units.mk0 ((1 : K) - u) hu) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨m, hm_add⟩ := heven
  have hcard_pos : 0 < Fintype.card Kˣ := Fintype.card_pos
  have hm_pos : 0 < m := by omega
  have hg_pow : g ^ (2 * m) = 1 := by
    have h2m : 2 * m = Fintype.card Kˣ := by omega
    rw [h2m]
    exact pow_card_eq_one
  let sqMap : Fin m → Kˣ := fun k ↦ g ^ (k : ℕ) * g ^ (k : ℕ)
  have hsub : Finset.univ.filter (IsSquare : Kˣ → Prop) ⊆ Finset.univ.image sqMap := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨y, rfl⟩ := hu.2
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    let M : ℤ := m
    have hM_pos : 0 < M := Int.natCast_pos.mpr hm_pos
    let r : ℕ := (z % M).toNat
    have hr_nonneg : 0 ≤ z % M := Int.emod_nonneg z hM_pos.ne'
    have hr_lt_int : z % M < M := Int.emod_lt_of_pos z hM_pos
    have hr_cast : (r : ℤ) = z % M := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r < m := Int.ofNat_lt.mp (hr_cast.trans_lt hr_lt_int)
    rw [Finset.mem_image]
    refine ⟨⟨r, hr_lt⟩, Finset.mem_univ _, ?_⟩
    have hz_div : M * (z / M) + (r : ℤ) = z := by
      rw [hr_cast]
      exact Int.mul_ediv_add_emod z M
    have h2z : z + z = ((2 * m : ℕ) : ℤ) * (z / M) + ((r : ℤ) + (r : ℤ)) := by
      push_cast [M] at hz_div ⊢
      linarith
    calc
      sqMap ⟨r, hr_lt⟩
        = g ^ (r : ℤ) * g ^ (r : ℤ) := by simp only [sqMap, zpow_natCast]
      _ = 1 ^ (z / M) * g ^ ((r : ℤ) + (r : ℤ)) := by rw [one_zpow, one_mul, zpow_add]
      _ = (g ^ ((2 * m : ℕ) : ℤ)) ^ (z / M) * g ^ ((r : ℤ) + (r : ℤ)) := by
          rw [zpow_natCast, hg_pow]
      _ = g ^ (((2 * m : ℕ) : ℤ) * (z / M) + ((r : ℤ) + (r : ℤ))) := by
          rw [← zpow_mul, ← zpow_add]
      _ = g ^ z * g ^ z := by rw [← h2z, zpow_add]
  have hsq_le : (Finset.univ.filter (IsSquare : Kˣ → Prop)).card ≤ m :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  let S₀ : Finset Kˣ := Finset.univ.erase 1
  let Sq₀ : Finset Kˣ := S₀.filter IsSquare
  let NSq₀ : Finset Kˣ := S₀ \ Sq₀
  have hS0_card : S₀.card = 2 * m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hm_add]
    omega
  have hSq0_eq : Sq₀ = (Finset.univ.filter (IsSquare : Kˣ → Prop)).erase 1 := by
    ext x
    simp only [Sq₀, S₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  have hone_mem : (1 : Kˣ) ∈ Finset.univ.filter (IsSquare : Kˣ → Prop) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact IsSquare.one
  have hone_le : 1 ≤ (Finset.univ.filter (IsSquare : Kˣ → Prop)).card :=
    Finset.one_le_card.mpr ⟨1, hone_mem⟩
  have hSq0_card : Sq₀.card = (Finset.univ.filter (IsSquare : Kˣ → Prop)).card - 1 := by
    rw [hSq0_eq, Finset.card_erase_of_mem hone_mem]
  have hpart : NSq₀.card + Sq₀.card = S₀.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset IsSquare S₀)
  have hlt : Sq₀.card < NSq₀.card := by omega
  let φ : Kˣ → Kˣ := fun u ↦ if h : (1 : K) - u = 0 then 1 else Units.mk0 ((1 : K) - u) h
  have hφ_val : ∀ {u : Kˣ}, u ≠ 1 → ((φ u : Kˣ) : K) = (1 : K) - u := by
    intro u hu
    have h1u : (1 : K) - u ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Units.ext h.symm)
    simp only [φ, h1u, ↓reduceDIte, Units.val_mk0]
  have hinj : Set.InjOn φ (NSq₀ : Set Kˣ) := by
    intro u₁ hu₁ u₂ hu₂ hφ_eq
    have hu₁_ne : u₁ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu₁).1).1
    have hu₂_ne : u₂ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu₂).1).1
    have hval := congrArg Units.val hφ_eq
    rw [hφ_val hu₁_ne, hφ_val hu₂_ne] at hval
    exact Units.ext (by linear_combination -hval)
  have himg_card : (NSq₀.image φ).card = NSq₀.card := Finset.card_image_of_injOn hinj
  have hnot_sub : ¬ NSq₀.image φ ⊆ Sq₀ := fun hsub_sq ↦ by
    have hle := Finset.card_le_card hsub_sq
    omega
  obtain ⟨w, hw_img, hw_not_sq⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hw_img
  have hu_s0 : u ∈ S₀ := (Finset.mem_sdiff.mp hu_mem).1
  have hu_nsq : ¬ IsSquare u := fun hsq ↦
    (Finset.mem_sdiff.mp hu_mem).2 (Finset.mem_filter.mpr ⟨hu_s0, hsq⟩)
  have hu_ne_one : u ≠ 1 := (Finset.mem_erase.mp hu_s0).1
  have hu1 : (1 : K) - u ≠ 0 := sub_ne_zero.mpr fun h ↦ hu_ne_one (Units.ext h.symm)
  have hφu_eq : φ u = Units.mk0 ((1 : K) - u) hu1 := by simp only [φ, hu1, ↓reduceDIte]
  have hφu_ne_one : φ u ≠ 1 := fun h1 ↦ by
    have hv := congrArg Units.val h1
    rw [hφ_val hu_ne_one, Units.val_one] at hv
    exact u.ne_zero (by linear_combination -hv)
  have hφu_s0 : φ u ∈ S₀ := Finset.mem_erase.mpr ⟨hφu_ne_one, Finset.mem_univ _⟩
  have hφu_nsq : ¬ IsSquare (φ u) := fun hsq ↦ hw_not_sq (Finset.mem_filter.mpr ⟨hφu_s0, hsq⟩)
  rw [hφu_eq] at hφu_nsq
  exact ⟨u, hu1, hu_nsq, hφu_nsq⟩

/-- **Pigeonhole Existence of Complementary Non-Squares**: in any finite field `K` whose unit group
`Kˣ` has even cardinality, there exists `u : Kˣ` with `1 - u ≠ 0` such that neither `u` nor `1 - u`
is a square in `Kˣ`. -/
theorem exists_nonSquare_one_sub_nonSquare (K : Type*) [Field K] [Finite K]
    (heven : Even (Nat.card Kˣ)) :
    ∃ (u : Kˣ) (hu : (1 : K) - u ≠ 0),
      ¬ IsSquare u ∧ ¬ IsSquare (Units.mk0 ((1 : K) - u) hu) := by
  let instFinUnits : Fintype Kˣ := Fintype.ofFinite Kˣ
  have heven_fin : Even (@Fintype.card Kˣ instFinUnits) := by
    rwa [@Nat.card_eq_fintype_card Kˣ instFinUnits] at heven
  exact @exists_nonSquare_pair_of_fintype K _ _ instFinUnits heven_fin

/-- Over every finite field `K`, every degree-`2` Milnor symbol `TauCeti.milnorSymbolTwo K a b`
vanishes (`Milnor, Corollary 9.9`). -/
theorem milnorSymbolTwo_eq_zero_of_finite (K : Type*) [Field K] [Finite K] (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K a b = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let x : TauCeti.MilnorKGroup K 2 := TauCeti.milnorSymbolTwo K g g
  have h2x : (2 : ℤ) • x = 0 := two_zsmul_milnorSymbolTwo_self K g
  have hx_zero : x = 0 := by
    rcases Nat.even_or_odd (Nat.card Kˣ) with heven | hodd
    · obtain ⟨u, hu1, hnu, hnv⟩ := exists_nonSquare_one_sub_nonSquare K heven
      set v : Kˣ := Units.mk0 ((1 : K) - u) hu1
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      obtain ⟨n, hgn⟩ := Subgroup.mem_zpowers_iff.mp (hg v)
      have hnv' : ¬ IsSquare (g ^ n) := by rwa [hgn]
      have hm_odd : Odd m := odd_of_not_isSquare_zpow hnu
      have hn_odd : Odd n := odd_of_not_isSquare_zpow hnv'
      have hmn_zero : (m * n) • x = 0 := by
        dsimp only [x]
        rw [← milnorSymbolTwo_zpow_zpow K g m n, hgn]
        exact TauCeti.milnorSymbolTwo_steinberg K (g ^ m) hu1
      exact eq_zero_of_two_zsmul_eq_zero_of_odd h2x (hm_odd.mul hn_odd) hmn_zero
    · obtain ⟨k, hk⟩ := hodd
      have hodd_int : Odd (Nat.card Kˣ : ℤ) := ⟨k, by omega⟩
      have hN_zero : (Nat.card Kˣ : ℤ) • x = 0 := by
        have hsym := milnorSymbolTwo_zpow_zpow K g (Nat.card Kˣ : ℤ) 1
        rw [mul_one, zpow_one, zpow_natCast, pow_card_eq_one'] at hsym
        dsimp only [x]
        rw [← hsym]
        exact ofAdd_eq_one.mp ((TauCeti.isSteinbergSymbol_milnorSymbolTwo K).map_one_left g)
      exact eq_zero_of_two_zsmul_eq_zero_of_odd h2x hodd_int hN_zero
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
  change TauCeti.milnorSymbolTwo K (g ^ m) (g ^ n) = 0
  rw [milnorSymbolTwo_zpow_zpow K g m n]
  change (m * n) • x = 0
  rw [hx_zero, smul_zero]

/-- **Steinberg's Theorem on Milnor $K_2$ of Finite Fields** (`Milnor, Corollary 9.9`): for every
finite field `K`, the degree-`2` Milnor $K$-group `TauCeti.MilnorKGroup K 2` is trivial. -/
theorem subsingleton_milnorKGroup_two_of_finite (K : Type*) [Field K] [Finite K] :
    Subsingleton (TauCeti.MilnorKGroup K 2) := by
  have hid_zero : AddMonoidHom.id (TauCeti.MilnorKGroup K 2) = 0 :=
    milnorKTwo_hom_ext fun a b ↦ milnorSymbolTwo_eq_zero_of_finite K a b
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := DFunLike.congr_fun hid_zero x
  have hy : y = 0 := DFunLike.congr_fun hid_zero y
  exact hx.trans hy.symm

/-- For every finite field `K`, `Nat.card (TauCeti.MilnorKGroup K 2) = 1`. -/
theorem natCard_milnorKGroup_two_of_finite (K : Type*) [Field K] [Finite K] :
    Nat.card (TauCeti.MilnorKGroup K 2) = 1 := by
  have hsub : Subsingleton (TauCeti.MilnorKGroup K 2) :=
    subsingleton_milnorKGroup_two_of_finite K
  exact @Nat.card_unique (TauCeti.MilnorKGroup K 2) ⟨0⟩ hsub

/-- Infinite-field contrast: over `ℚ`, the Milnor symbol `{-1, -1}` in `TauCeti.MilnorKGroup ℚ 2`
is nonzero. -/
theorem milnorSymbolTwo_rat_neg_one_ne_zero :
    TauCeti.milnorSymbolTwo ℚ (-1) (-1) ≠ 0 := by
  have h := TauCeti.milnorSymbol_neg_one_ne_zero 2
  rwa [TauCeti.milnorSymbol_fin_two] at h

/-- Infinite-field contrast: `TauCeti.MilnorKGroup ℚ 2` is nontrivial. -/
theorem nontrivial_milnorKGroup_rat_two :
    Nontrivial (TauCeti.MilnorKGroup ℚ 2) :=
  ⟨⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1), 0, milnorSymbolTwo_rat_neg_one_ne_zero⟩⟩

end FiniteFieldVanishing

/-! ### Milnor's Weyl and Diagonal Steinberg Elements -/

section WeylAndDiagElem

/-- Milnor's **Weyl element** `w_{ij}(u) := x_{ij}(u) * x_{ji}(-u⁻¹) * x_{ij}(u)` in
`PaperLib.Algebra.KTheory.SteinbergGroup R` for distinct indices `i ≠ j` in `ℕ` and a unit `u :
Rˣ`. -/
@[expose]
noncomputable def weylElem (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    PaperLib.Algebra.KTheory.SteinbergGroup R :=
  PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R) *
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R) *
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R)

/-- Explicit defining formula for `weylElem`. -/
theorem weylElem_def (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    weylElem R hij u =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R) :=
  rfl

/-- Milnor's **diagonal Steinberg element** `h_{ij}(u) := w_{ij}(u) * w_{ij}(-1)` in
`PaperLib.Algebra.KTheory.SteinbergGroup R` for distinct indices `i ≠ j` in `ℕ` and a unit `u :
Rˣ`. -/
@[expose]
noncomputable def diagElem (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    PaperLib.Algebra.KTheory.SteinbergGroup R :=
  weylElem R hij u * weylElem R hij (-1)

/-- Explicit defining formula for `diagElem`. -/
theorem diagElem_def (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    diagElem R hij u = weylElem R hij u * weylElem R hij (-1) :=
  rfl

/-- Inverting `weylElem R hij u` negates its unit parameter: `(w_{ij}(u))⁻¹ = w_{ij}(-u)`. -/
@[simp]
theorem weylElem_inv (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    (weylElem R hij u)⁻¹ = weylElem R hij (-u) := by
  have hneg_inv : (-((-u)⁻¹ : Rˣ) : R) = -(-(u⁻¹ : Rˣ) : R) := by
    have hu_inv : ((-u)⁻¹ : Rˣ) = -(u⁻¹ : Rˣ) :=
      inv_eq_of_mul_eq_one_right (Units.ext (by
        rw [Units.val_mul, Units.val_neg, Units.val_neg, neg_mul_neg, Units.mul_inv,
          Units.val_one]))
    rw [hu_inv, Units.val_neg]
  rw [weylElem_def, weylElem_def, mul_inv_rev, mul_inv_rev, IndexedSteinbergGroup.gen_inv,
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv, Units.val_neg, hneg_inv, ← mul_assoc]

/-- Evaluating `diagElem R hij` at `1 : Rˣ` gives `1` in `SteinbergGroup R`. -/
@[simp]
theorem diagElem_one (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) :
    diagElem R hij 1 = 1 := by
  rw [diagElem_def, ← weylElem_inv R hij 1, mul_inv_cancel]

/-- Covariant functoriality of `weylElem` under a ring homomorphism `f : R →+* S`. -/
theorem map_weylElem {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {i j : ℕ} (hij : i ≠ j)
    (u : Rˣ) :
    PaperLib.Algebra.KTheory.SteinbergGroup.map f (weylElem R hij u) =
      weylElem S hij (Units.map (f : R →* S) u) := by
  have hinv : f (-(u⁻¹ : Rˣ) : R) = -(((Units.map (f : R →* S) u)⁻¹ : Sˣ) : S) := by
    rw [map_neg, ← map_inv (Units.map (f : R →* S)) u]
    rfl
  rw [weylElem_def, map_mul, map_mul, PaperLib.Algebra.KTheory.SteinbergGroup.map_gen,
    PaperLib.Algebra.KTheory.SteinbergGroup.map_gen, hinv, weylElem_def]
  rfl

/-- Covariant functoriality of `diagElem` under a ring homomorphism `f : R →+* S`. -/
theorem map_diagElem {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {i j : ℕ} (hij : i ≠ j)
    (u : Rˣ) :
    PaperLib.Algebra.KTheory.SteinbergGroup.map f (diagElem R hij u) =
      diagElem S hij (Units.map (f : R →* S) u) := by
  have hneg1 : Units.map (f : R →* S) (-1 : Rˣ) = (-1 : Sˣ) := by
    ext
    simp
  rw [diagElem_def, map_mul, map_weylElem, map_weylElem, hneg1, diagElem_def]

private lemma gen_conj_right {R : Type*} [Ring R] {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (s t : R) :
    IndexedSteinbergGroup.gen hab s * IndexedSteinbergGroup.gen hbc t *
        (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hab s)⁻¹ =
      IndexedSteinbergGroup.gen hac (s * t) * IndexedSteinbergGroup.gen hbc t := by
  calc
    IndexedSteinbergGroup.gen hab s * IndexedSteinbergGroup.gen hbc t *
        (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hab s)⁻¹
      = ⁅IndexedSteinbergGroup.gen hab s, IndexedSteinbergGroup.gen hbc t⁆ *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hbc t := by
        rw [commutatorElement_def]
        group
    _ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hac (s * t) *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hbc t := by
        rw [PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hab hbc hac s t]

private lemma gen_conj_left {R : Type*} [Ring R] {a b c : ℕ} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (s t : R) :
    IndexedSteinbergGroup.gen hab s * IndexedSteinbergGroup.gen hca t *
        (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hab s)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hcb (-(t * s)) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hca t := by
  calc
    IndexedSteinbergGroup.gen hab s * IndexedSteinbergGroup.gen hca t *
        (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hab s)⁻¹
      = ⁅IndexedSteinbergGroup.gen hca t, IndexedSteinbergGroup.gen hab s⁆⁻¹ *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hca t := by
        rw [← commutatorElement_inv, commutatorElement_def]
        group
    _ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hcb (-(t * s)) *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hca t := by
        rw [PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hca hab hcb t s,
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv]

private lemma gen_conj_comm {R : Type*} [Ring R] {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (hbc : b ≠ c) (had : a ≠ d) (s t : R) :
    IndexedSteinbergGroup.gen hab s * IndexedSteinbergGroup.gen hcd t *
        (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hab s)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hcd t := by
  rw [(IndexedSteinbergGroup.commute_gen hab hcd hbc had s t).eq, mul_inv_cancel_right]

private lemma conj_mul_distrib {G : Type*} [Group G] (g x y : G) :
    g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by
  group

/-- Conjugation of `x_{jk}(r)` (`k ∉ {i, j}`) by `weylElem R hij u` gives `x_{ik}(u * r)`
(`Milnor, Lemma 9.2`). -/
theorem weylElem_conj_gen_jk (R : Type*) [Ring R] {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (u : Rˣ) (r : R) :
    weylElem R hij u * IndexedSteinbergGroup.gen hjk r * (weylElem R hij u)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((u : R) * r) := by
  let a := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R)
  let b := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R)
  have h1 : a * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk r * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((u : R) * r) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk r :=
    gen_conj_right hij hjk hik (u : R) r
  have h2 : b * (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((u : R) * r) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk r) * b⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((u : R) * r) := by
    have hprod : (-(u⁻¹ : Rˣ) : R) * ((u : R) * r) = -r := by
      rw [neg_mul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [conj_mul_distrib, gen_conj_right hij.symm hik hjk (-(u⁻¹ : Rˣ) : R) ((u : R) * r),
      gen_conj_comm hij.symm hjk hij hjk (-(u⁻¹ : Rˣ) : R) r, hprod, mul_assoc,
      (IndexedSteinbergGroup.commute_gen hik hjk hjk.symm hik ((u : R) * r) r).eq,
      ← mul_assoc, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_zero, one_mul]
  have h3 : a * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((u : R) * r) * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((u : R) * r) :=
    gen_conj_comm hij hik hij.symm hik (u : R) ((u : R) * r)
  calc
    weylElem R hij u * IndexedSteinbergGroup.gen hjk r * (weylElem R hij u)⁻¹
      = a * (b * (a * IndexedSteinbergGroup.gen hjk r * a⁻¹) * b⁻¹) * a⁻¹ := by
        dsimp only [weylElem, a, b]
        group
    _ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((u : R) * r) := by rw [h1, h2, h3]

/-- Conjugation of `x_{ik}(r)` (`k ∉ {i, j}`) by `weylElem R hij u` gives `x_{jk}(-u⁻¹ * r)`. -/
theorem weylElem_conj_gen_ik (R : Type*) [Ring R] {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (u : Rˣ) (r : R) :
    weylElem R hij u * IndexedSteinbergGroup.gen hik r * (weylElem R hij u)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk (-(u⁻¹ : Rˣ) * r) := by
  let a := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R)
  let b := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R)
  have h1 : a * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r :=
    gen_conj_comm hij hik hij.symm hik (u : R) r
  have h2 : b * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r * b⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk (-(u⁻¹ : Rˣ) * r) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r :=
    gen_conj_right hij.symm hik hjk (-(u⁻¹ : Rˣ) : R) r
  have h3 : a * (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk (-(u⁻¹ : Rˣ) * r) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r) * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk (-(u⁻¹ : Rˣ) * r) := by
    have hprod : (u : R) * (-(u⁻¹ : Rˣ) * r) = -r := by
      rw [neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    rw [conj_mul_distrib, gen_conj_right hij hjk hik (u : R) (-(u⁻¹ : Rˣ) * r),
      gen_conj_comm hij hik hij.symm hik (u : R) r, hprod, mul_assoc,
      (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commute_gen hjk hik hik.symm hjk _ r).eq,
      ← mul_assoc, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_zero, one_mul]
  calc
    weylElem R hij u * IndexedSteinbergGroup.gen hik r * (weylElem R hij u)⁻¹
      = a * (b * (a * IndexedSteinbergGroup.gen hik r * a⁻¹) * b⁻¹) * a⁻¹ := by
        dsimp only [weylElem, a, b]
        group
    _ = IndexedSteinbergGroup.gen hjk (-(u⁻¹ : Rˣ) * r) := by rw [h1, h2, h3]

/-- Conjugation of `x_{kj}(r)` (`k ∉ {i, j}`) by `weylElem R hij u` gives `x_{ki}(r * u⁻¹)`. -/
theorem weylElem_conj_gen_kj (R : Type*) [Ring R] {i j k : ℕ} (hij : i ≠ j) (hkj : k ≠ j)
    (hki : k ≠ i) (u : Rˣ) (r : R) :
    weylElem R hij u * IndexedSteinbergGroup.gen hkj r * (weylElem R hij u)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki (r * (u⁻¹ : Rˣ)) := by
  let a := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R)
  let b := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R)
  have h1 : a * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj r * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj r :=
    gen_conj_comm hij hkj hkj.symm hij (u : R) r
  have h2 : b * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj r * b⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki (r * (u⁻¹ : Rˣ)) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj r := by
    have hprod : -(r * (-(u⁻¹ : Rˣ) : R)) = r * (u⁻¹ : Rˣ) := by rw [mul_neg, neg_neg]
    rw [gen_conj_left hij.symm hkj hki (-(u⁻¹ : Rˣ) : R) r, hprod]
  have h3 : a * (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki (r * (u⁻¹ : Rˣ)) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj r) * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki (r * (u⁻¹ : Rˣ)) := by
    have hprod : -(r * (u⁻¹ : Rˣ) * (u : R)) = -r := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [conj_mul_distrib, gen_conj_left hij hki hkj (u : R) (r * (u⁻¹ : Rˣ)),
      gen_conj_comm hij hkj hkj.symm hij (u : R) r, hprod, mul_assoc,
      (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commute_gen hki hkj hki.symm hkj _ r).eq,
      ← mul_assoc, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_zero, one_mul]
  calc
    weylElem R hij u * IndexedSteinbergGroup.gen hkj r * (weylElem R hij u)⁻¹
      = a * (b * (a * IndexedSteinbergGroup.gen hkj r * a⁻¹) * b⁻¹) * a⁻¹ := by
        dsimp only [weylElem, a, b]
        group
    _ = IndexedSteinbergGroup.gen hki (r * (u⁻¹ : Rˣ)) := by rw [h1, h2, h3]

/-- Conjugation of `x_{ki}(r)` (`k ∉ {i, j}`) by `weylElem R hij u` gives `x_{kj}(-(r * u))`. -/
theorem weylElem_conj_gen_ki (R : Type*) [Ring R] {i j k : ℕ} (hij : i ≠ j) (hkj : k ≠ j)
    (hki : k ≠ i) (u : Rˣ) (r : R) :
    weylElem R hij u * IndexedSteinbergGroup.gen hki r * (weylElem R hij u)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj (-(r * (u : R))) := by
  let a := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R)
  let b := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R)
  have h1 : a * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki r * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj (-(r * (u : R))) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki r :=
    gen_conj_left hij hki hkj (u : R) r
  have h2 : b * (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj (-(r * (u : R))) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki r) * b⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj (-(r * (u : R))) := by
    have hprod : -(-(r * (u : R)) * (-(u⁻¹ : Rˣ) : R)) = -r := by
      rw [neg_mul_neg, mul_assoc, Units.mul_inv, mul_one]
    rw [conj_mul_distrib, gen_conj_left hij.symm hkj hki (-(u⁻¹ : Rˣ) : R) (-(r * (u : R))),
      gen_conj_comm hij.symm hki hki.symm hij.symm (-(u⁻¹ : Rˣ) : R) r, hprod, mul_assoc,
      (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commute_gen hkj hki hkj.symm hki _ r).eq,
      ← mul_assoc, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_zero, one_mul]
  have h3 : a * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj (-(r * (u : R))) * a⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj (-(r * (u : R))) :=
    gen_conj_comm hij hkj hkj.symm hij (u : R) (-(r * (u : R)))
  calc
    weylElem R hij u * IndexedSteinbergGroup.gen hki r * (weylElem R hij u)⁻¹
      = a * (b * (a * IndexedSteinbergGroup.gen hki r * a⁻¹) * b⁻¹) * a⁻¹ := by
        dsimp only [weylElem, a, b]
        group
    _ = IndexedSteinbergGroup.gen hkj (-(r * (u : R))) := by rw [h1, h2, h3]

private lemma conj_commutatorElement {G : Type*} [Group G] (g x y : G) :
    g * ⁅x, y⁆ * g⁻¹ = ⁅g * x * g⁻¹, g * y * g⁻¹⁆ := by
  simp only [commutatorElement_def]
  group

/-- Opposite-root conjugation: `weylElem R hij u` conjugates `x_{ij}(r)` to
`x_{ji}(-(u⁻¹ * r * u⁻¹))`. -/
theorem weylElem_conj_gen_ij (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) (r : R) :
    weylElem R hij u * IndexedSteinbergGroup.gen hij r * (weylElem R hij u)⁻¹ =
      IndexedSteinbergGroup.gen hij.symm (-((u⁻¹ : Rˣ) * r * (u⁻¹ : Rˣ))) := by
  let k := max i j + 1
  have hik : i ≠ k := by omega
  have hjk : j ≠ k := by omega
  have hsplit : PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij r =
      ⁅PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r,
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk.symm 1⁆ := by
    rw [IndexedSteinbergGroup.commutatorElement_gen hik hjk.symm hij r 1, mul_one]
  rw [hsplit, conj_commutatorElement, weylElem_conj_gen_ik R hij hjk hik u r,
    weylElem_conj_gen_kj R hij hjk.symm hik.symm u 1, one_mul,
    IndexedSteinbergGroup.commutatorElement_gen hjk hik.symm hij.symm, neg_mul, neg_mul]

/-- Opposite-root conjugation: `weylElem R hij u` conjugates `x_{ji}(r)` to
`x_{ij}(-(u * r * u))`. -/
theorem weylElem_conj_gen_ji (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) (r : R) :
    weylElem R hij u * IndexedSteinbergGroup.gen hij.symm r * (weylElem R hij u)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (-((u : R) * r * (u : R))) := by
  let k := max i j + 1
  have hik : i ≠ k := by omega
  have hjk : j ≠ k := by omega
  have hsplit : PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm r =
      ⁅PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk r,
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik.symm 1⁆ := by
    rw [IndexedSteinbergGroup.commutatorElement_gen hjk hik.symm hij.symm r 1, mul_one]
  rw [hsplit, conj_commutatorElement, weylElem_conj_gen_jk R hij hjk hik u r,
    weylElem_conj_gen_ki R hij hjk.symm hik.symm u 1, one_mul,
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hik hjk.symm hij, mul_neg]

/-- Milnor's Weyl symmetry identity: `w_{ji}(-u⁻¹) = w_{ij}(u)` in `SteinbergGroup R`. -/
theorem weylElem_symm (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    weylElem R hij.symm (-u⁻¹) = weylElem R hij u := by
  have h1 : -((u⁻¹ : Rˣ) * (u : R) * (u⁻¹ : Rˣ)) = (-(u⁻¹ : Rˣ) : R) := by
    rw [Units.inv_mul, one_mul]
  have h2 : -((u : R) * (-(u⁻¹ : Rˣ) : R) * (u : R)) = (u : R) := by
    rw [mul_neg, Units.mul_inv, neg_one_mul, neg_neg]
  have hneg_inv : (-((-u⁻¹)⁻¹ : Rˣ) : R) = (u : R) := by
    have hinv_eq : ((-u⁻¹)⁻¹ : Rˣ) = -u :=
      inv_eq_of_mul_eq_one_right (Units.ext (by
        rw [Units.val_mul, Units.val_neg, Units.val_neg, neg_mul_neg, Units.inv_mul,
          Units.val_one]))
    rw [hinv_eq, Units.val_neg, neg_neg]
  calc
    weylElem R hij.symm (-u⁻¹)
      = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R) *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R) *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R) := by
        rw [weylElem_def, hneg_inv, Units.val_neg]
    _ = (weylElem R hij u * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R) *
            (weylElem R hij u)⁻¹) *
          (weylElem R hij u * IndexedSteinbergGroup.gen hij.symm (-(u⁻¹ : Rˣ) : R) *
            (weylElem R hij u)⁻¹) *
          (weylElem R hij u * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (u : R) *
            (weylElem R hij u)⁻¹) := by
        rw [weylElem_conj_gen_ij, weylElem_conj_gen_ji, h1, h2]
    _ = weylElem R hij u * weylElem R hij u * (weylElem R hij u)⁻¹ := by
        dsimp only [weylElem]
        group
    _ = weylElem R hij u := mul_inv_cancel_right _ _

private lemma matrix_weyl_eq {R m : Type*} [Ring R] [Fintype m] [DecidableEq m] {i j : m}
    (hij : i ≠ j) (u : Rˣ) :
    ((1 + Matrix.single i j (u : R)) * (1 + Matrix.single j i (-(u⁻¹ : Rˣ) : R)) *
        (1 + Matrix.single i j (u : R)) : Matrix m m R) =
      1 - Matrix.single i i 1 - Matrix.single j j 1 + Matrix.single i j (u : R) -
        Matrix.single j i ((u⁻¹ : Rˣ) : R) := by
  have h12 :
      ((1 + Matrix.single i j (u : R)) * (1 + Matrix.single j i (-(u⁻¹ : Rˣ) : R)) :
        Matrix m m R) =
        1 - Matrix.single i i 1 + Matrix.single i j (u : R) -
          Matrix.single j i ((u⁻¹ : Rˣ) : R) := by
    have hii : Matrix.single i j (u : R) * Matrix.single j i (-(u⁻¹ : Rˣ) : R) =
        -Matrix.single i i 1 := by
      rw [Matrix.single_mul_single_same, mul_neg, Units.mul_inv, ← Matrix.single_neg]
    rw [mul_add, mul_one, add_mul, one_mul, hii, ← Matrix.single_neg]
    abel
  rw [h12]
  have h_ii_ij : Matrix.single i i (1 : R) * Matrix.single i j (u : R) =
      Matrix.single i j (u : R) := by
    rw [Matrix.single_mul_single_same, one_mul]
  have h_ij_ij : Matrix.single i j (u : R) * Matrix.single i j (u : R) = 0 := by
    simp [hij.symm]
  have h_ji_ij : Matrix.single j i ((u⁻¹ : Rˣ) : R) * Matrix.single i j (u : R) =
      Matrix.single j j 1 := by
    rw [Matrix.single_mul_single_same, Units.inv_mul]
  simp only [mul_add, sub_mul, add_mul, mul_one, one_mul, h_ii_ij, h_ij_ij, h_ji_ij]
  abel

private lemma matrix_diag_eq {R m : Type*} [Ring R] [Fintype m] [DecidableEq m] {i j : m}
    (hij : i ≠ j) (u : Rˣ) :
    ((1 + Matrix.single i j (u : R)) * (1 + Matrix.single j i (-(u⁻¹ : Rˣ) : R)) *
          (1 + Matrix.single i j (u : R)) *
        ((1 + Matrix.single i j ((-1 : Rˣ) : R)) *
          (1 + Matrix.single j i (-((-1 : Rˣ)⁻¹ : Rˣ) : R)) *
          (1 + Matrix.single i j ((-1 : Rˣ) : R))) : Matrix m m R) =
      (TauCeti.diagGL (Function.update (Function.update 1 j u⁻¹) i u) : Matrix m m R) := by
  rw [matrix_weyl_eq hij u, matrix_weyl_eq hij (-1)]
  let P : Matrix m m R := 1 - Matrix.single i i 1 - Matrix.single j j 1
  have hP_ii : Matrix.single i i (1 : R) * P = 0 := by
    dsimp only [P]
    simp [mul_sub, hij]
  have hP_jj : Matrix.single j j (1 : R) * P = 0 := by
    dsimp only [P]
    simp [mul_sub, hij.symm]
  have hPP : P * P = P := by
    calc
      P * P = 1 * P - Matrix.single i i (1 : R) * P - Matrix.single j j (1 : R) * P := by
        dsimp only [P]
        rw [sub_mul, sub_mul]
      _ = P := by rw [one_mul, hP_ii, hP_jj, sub_zero, sub_zero]
  have hP_ij : ∀ r : R, P * Matrix.single i j r = 0 := fun r ↦ by
    dsimp only [P]
    simp [sub_mul, hij.symm]
  have hP_ji : ∀ r : R, P * Matrix.single j i r = 0 := fun r ↦ by
    dsimp only [P]
    simp [sub_mul, hij]
  have hij_P : ∀ r : R, Matrix.single i j r * P = 0 := fun r ↦ by
    dsimp only [P]
    simp [mul_sub, hij.symm]
  have hji_P : ∀ r : R, Matrix.single j i r * P = 0 := fun r ↦ by
    dsimp only [P]
    simp [mul_sub, hij]
  have hoff :
      (Matrix.single i j (u : R) - Matrix.single j i ((u⁻¹ : Rˣ) : R)) *
          (Matrix.single i j ((-1 : Rˣ) : R) - Matrix.single j i (((-1 : Rˣ)⁻¹ : Rˣ) : R)) =
        Matrix.single i i (u : R) + Matrix.single j j ((u⁻¹ : Rˣ) : R) := by
    have hm1_inv : (((-1 : Rˣ)⁻¹ : Rˣ) : R) = -1 := by simp
    have hz1 : Matrix.single i j (u : R) * Matrix.single i j (-1 : R) = 0 := by simp [hij.symm]
    have hz2 : Matrix.single j i ((u⁻¹ : Rˣ) : R) * Matrix.single j i (-1 : R) = 0 := by
      simp [hij]
    rw [Units.val_neg, Units.val_one, hm1_inv, mul_sub, sub_mul, sub_mul, hz1, hz2,
      Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_neg, mul_one, mul_neg,
      mul_one, ← Matrix.single_neg, ← Matrix.single_neg]
    abel
  have hprod :
      (P + (Matrix.single i j (u : R) - Matrix.single j i ((u⁻¹ : Rˣ) : R))) *
          (P + (Matrix.single i j ((-1 : Rˣ) : R) - Matrix.single j i (((-1 : Rˣ)⁻¹ : Rˣ) : R))) =
        P + (Matrix.single i i (u : R) + Matrix.single j j ((u⁻¹ : Rˣ) : R)) := by
    have hPM :
        P * (Matrix.single i j ((-1 : Rˣ) : R) - Matrix.single j i (((-1 : Rˣ)⁻¹ : Rˣ) : R)) =
          0 := by
      rw [mul_sub, hP_ij, hP_ji, sub_zero]
    have hMP : (Matrix.single i j (u : R) - Matrix.single j i ((u⁻¹ : Rˣ) : R)) * P = 0 := by
      rw [sub_mul, hij_P, hji_P, sub_zero]
    rw [mul_add, add_mul, add_mul, hPP, hMP, hPM, hoff, add_zero, zero_add]
  have hrew :
      (1 - Matrix.single i i 1 - Matrix.single j j 1 + Matrix.single i j (u : R) -
            Matrix.single j i ((u⁻¹ : Rˣ) : R)) *
          (1 - Matrix.single i i 1 - Matrix.single j j 1 + Matrix.single i j ((-1 : Rˣ) : R) -
            Matrix.single j i (((-1 : Rˣ)⁻¹ : Rˣ) : R)) =
        P + (Matrix.single i i (u : R) + Matrix.single j j ((u⁻¹ : Rˣ) : R)) := by
    have hl : 1 - Matrix.single i i 1 - Matrix.single j j 1 + Matrix.single i j (u : R) -
        Matrix.single j i ((u⁻¹ : Rˣ) : R) =
        P + (Matrix.single i j (u : R) - Matrix.single j i ((u⁻¹ : Rˣ) : R)) := by
      dsimp only [P]
      abel
    have hr : 1 - Matrix.single i i 1 - Matrix.single j j 1 + Matrix.single i j ((-1 : Rˣ) : R) -
        Matrix.single j i (((-1 : Rˣ)⁻¹ : Rˣ) : R) =
        P + (Matrix.single i j ((-1 : Rˣ) : R) - Matrix.single j i (((-1 : Rˣ)⁻¹ : Rˣ) : R)) := by
      dsimp only [P]
      abel
    rw [hl, hr, hprod]
  rw [hrew]
  ext p q
  dsimp only [P]
  simp only [TauCeti.diagGL_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.single_apply, Function.update_apply, Pi.one_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : p = i
    · subst hpi
      simp [hij.symm]
    · by_cases hpj : p = j
      · subst hpj
        simp [hpi, hij]
      · simp [hpi, hpj, Ne.symm hpi, Ne.symm hpj]
  · have hi_pq : ¬(i = p ∧ i = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
    have hj_pq : ¬(j = p ∧ j = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
    simp [hpq, hi_pq, hj_pq]

/-- For every matrix size `M` exceeding both `i` and `j`,
`PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R`
maps `diagElem R hij u` to the stabilized invertible diagonal `M × M` matrix with `u` at `(i, i)`,
`u⁻¹` at `(j, j)`, and `1` elsewhere on the diagonal. -/
theorem toStableGL_diagElem_of_lt (R : Type*) [Ring R] {i j M : ℕ} (hi : i < M) (hj : j < M)
    (hij : i ≠ j) (u : Rˣ) :
    PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R (diagElem R hij u) =
      TauCeti.StableGeneralLinearGroup.of R M
        (TauCeti.diagGL (Function.update (Function.update 1 ⟨j, hj⟩ u⁻¹) ⟨i, hi⟩ u)) := by
  let i' : Fin M := ⟨i, hi⟩
  let j' : Fin M := ⟨j, hj⟩
  have hij' : i' ≠ j' := Fin.ne_of_val_ne hij
  rw [diagElem_def, weylElem_def, weylElem_def]
  simp only [map_mul]
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt hi hj hij (u : R),
    PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt hj hi hij.symm (-(u⁻¹ : Rˣ) : R),
    PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt hi hj hij ((-1 : Rˣ) : R),
    SteinbergGroup.toStableGL_gen_of_lt hj hi hij.symm (-((-1 : Rˣ)⁻¹ : Rˣ) : R)]
  simp only [← map_mul]
  refine congrArg (TauCeti.StableGeneralLinearGroup.of R M) (Units.ext ?_)
  simpa only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single] using
    matrix_diag_eq hij' u

/-- At minimal stabilization size `max i j + 1`,
`PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R` maps
`diagElem R hij u` to the diagonal element with `u` at `i` and `u⁻¹` at `j`. -/
theorem toStableGL_diagElem (R : Type*) [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R (diagElem R hij u) =
      TauCeti.StableGeneralLinearGroup.of R (max i j + 1)
        (TauCeti.diagGL
          (Function.update
            (Function.update 1 ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ u⁻¹)
            ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ u)) :=
  toStableGL_diagElem_of_lt R (Nat.lt_succ_of_le (le_max_left i j))
    (Nat.lt_succ_of_le (le_max_right i j)) hij u

/-- Specialization at `(0, 1)`: `toStableGL R (diagElem R Nat.zero_ne_one u)` is the stabilized
`2 × 2` diagonal matrix `diag(u, u⁻¹)`. -/
theorem toStableGL_diagElem_zero_one (R : Type*) [Ring R] (u : Rˣ) :
    PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R (diagElem R Nat.zero_ne_one u) =
      TauCeti.StableGeneralLinearGroup.of R 2 (TauCeti.diagGL ![u, u⁻¹]) := by
  rw [toStableGL_diagElem_of_lt R (M := 2) (by omega) (by omega) Nat.zero_ne_one u]
  refine congrArg (TauCeti.StableGeneralLinearGroup.of R 2) (congrArg TauCeti.diagGL (funext ?_))
  intro k
  fin_cases k
  · rfl
  · rfl

end WeylAndDiagElem

/-! ### Milnor's Steinberg Symbol in `AlgebraicK2 R` and the Comparison Homomorphism -/

section SteinbergK2Symbol

/-- Over a commutative ring `R`, the multiplicativity defect
`diagElem R hij u * diagElem R hij v * (diagElem R hij (u * v))⁻¹` lies in
`ker(PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R)`. -/
theorem diagElem_mul_defect_mem_ker (R : Type*) [CommRing R] {i j : ℕ} (hij : i ≠ j)
    (u v : Rˣ) :
    diagElem R hij u * diagElem R hij v * (diagElem R hij (u * v))⁻¹ ∈
      (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker := by
  let M := max i j + 1
  have hi : i < M := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < M := Nat.lt_succ_of_le (le_max_right i j)
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, toStableGL_diagElem_of_lt R hi hj hij u,
    toStableGL_diagElem_of_lt R hi hj hij v, toStableGL_diagElem_of_lt R hi hj hij (u * v),
    ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]
  suffices htuple :
      Function.update (Function.update (1 : Fin M → Rˣ) ⟨j, hj⟩ u⁻¹) ⟨i, hi⟩ u *
        Function.update (Function.update (1 : Fin M → Rˣ) ⟨j, hj⟩ v⁻¹) ⟨i, hi⟩ v *
        (Function.update (Function.update (1 : Fin M → Rˣ) ⟨j, hj⟩ (u * v)⁻¹) ⟨i, hi⟩ (u * v))⁻¹ =
        1 by
    rw [htuple, map_one, map_one]
  refine funext fun k ↦ ?_
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply, Function.update_apply]
  by_cases hki : k = ⟨i, hi⟩
  · simp only [hki, ↓reduceIte, mul_inv_cancel]
  · simp only [hki, ↓reduceIte]
    by_cases hkj : k = ⟨j, hj⟩
    · simp only [hkj, ↓reduceIte, inv_inv]
      calc
        u⁻¹ * v⁻¹ * (u * v) = (u⁻¹ * u) * (v⁻¹ * v) := by ac_rfl
        _ = 1 := by rw [inv_mul_cancel, inv_mul_cancel, mul_one]
    · simp only [hkj, ↓reduceIte, mul_one, inv_one]

/-- **Milnor's Steinberg symbol** `{u, v}_St := h_{01}(u) * h_{01}(v) * (h_{01}(u * v))⁻¹` in
`PaperLib.Algebra.KTheory.AlgebraicK2 R` over a commutative ring `R` (`Milnor, §§8–9`). -/
@[expose]
noncomputable def steinbergK2Symbol (R : Type*) [CommRing R] (u v : Rˣ) :
    PaperLib.Algebra.KTheory.AlgebraicK2 R :=
  ⟨diagElem R Nat.zero_ne_one u * diagElem R Nat.zero_ne_one v *
      (diagElem R Nat.zero_ne_one (u * v))⁻¹,
    diagElem_mul_defect_mem_ker R Nat.zero_ne_one u v⟩

/-- Explicit characterization of `steinbergK2Symbol R u v` in `AlgebraicK2 R`. -/
theorem steinbergK2Symbol_def (R : Type*) [CommRing R] (u v : Rˣ) :
    steinbergK2Symbol R u v =
      ⟨diagElem R Nat.zero_ne_one u * diagElem R Nat.zero_ne_one v *
          (diagElem R Nat.zero_ne_one (u * v))⁻¹,
        diagElem_mul_defect_mem_ker R Nat.zero_ne_one u v⟩ :=
  rfl

/-- Underlying Steinberg-group element of `steinbergK2Symbol R u v`. -/
@[simp]
theorem coe_steinbergK2Symbol (R : Type*) [CommRing R] (u v : Rˣ) :
    (steinbergK2Symbol R u v : PaperLib.Algebra.KTheory.SteinbergGroup R) =
      diagElem R Nat.zero_ne_one u * diagElem R Nat.zero_ne_one v *
        (diagElem R Nat.zero_ne_one (u * v))⁻¹ :=
  rfl

private lemma diagElem_conj_gen_ik (R : Type*) [Ring R] {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (v : Rˣ) (r : R) :
    diagElem R hij v * IndexedSteinbergGroup.gen hik r * (diagElem R hij v)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((v : R) * r) := by
  have h1 : -((-1 : Rˣ)⁻¹ : Rˣ) * r = r := by simp
  calc
    diagElem R hij v * IndexedSteinbergGroup.gen hik r * (diagElem R hij v)⁻¹
      = weylElem R hij v *
          (weylElem R hij (-1) * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r *
            (weylElem R hij (-1))⁻¹) *
          (weylElem R hij v)⁻¹ := by
        rw [diagElem_def]
        group
    _ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik ((v : R) * r) := by
        rw [weylElem_conj_gen_ik R hij hjk hik (-1) r, h1, weylElem_conj_gen_jk R hij hjk hik v r]

private lemma diagElem_conj_gen_ki (R : Type*) [Ring R] {i j k : ℕ} (hij : i ≠ j) (hkj : k ≠ j)
    (hki : k ≠ i) (v : Rˣ) (r : R) :
    diagElem R hij v * IndexedSteinbergGroup.gen hki r * (diagElem R hij v)⁻¹ =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki (r * (v⁻¹ : Rˣ)) := by
  have h1 : -(r * ((-1 : Rˣ) : R)) = r := by simp
  calc
    diagElem R hij v * IndexedSteinbergGroup.gen hki r * (diagElem R hij v)⁻¹
      = weylElem R hij v *
          (weylElem R hij (-1) * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki r *
            (weylElem R hij (-1))⁻¹) *
          (weylElem R hij v)⁻¹ := by
        rw [diagElem_def]
        group
    _ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki (r * (v⁻¹ : Rˣ)) := by
        rw [weylElem_conj_gen_ki R hij hkj hki (-1) r, h1, weylElem_conj_gen_kj R hij hkj hki v r]

private lemma diagElem_zero_two_conj_weylElem_zero_one (R : Type*) [CommRing R] (u v : Rˣ) :
    diagElem R (by decide : 0 ≠ 2) v * weylElem R Nat.zero_ne_one u *
        (diagElem R (by decide : 0 ≠ 2) v)⁻¹ =
      weylElem R Nat.zero_ne_one (u * v) := by
  let g := diagElem R (by decide : 0 ≠ 2) v
  have hvu : (v : R) * (u : R) = ((u * v : Rˣ) : R) := by
    rw [Units.val_mul, mul_comm]
  have hinv : (-(u⁻¹ : Rˣ) : R) * (v⁻¹ : Rˣ) = -(((u * v)⁻¹ : Rˣ) : R) := by
    rw [mul_inv, Units.val_mul, neg_mul]
  calc
    g * weylElem R Nat.zero_ne_one u * g⁻¹
      = (g * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one (u : R) * g⁻¹) *
          (g * IndexedSteinbergGroup.gen Nat.zero_ne_one.symm (-(u⁻¹ : Rˣ) : R) * g⁻¹) *
          (g * IndexedSteinbergGroup.gen Nat.zero_ne_one (u : R) * g⁻¹) := by
        dsimp only [weylElem]
        group
    _ = weylElem R Nat.zero_ne_one (u * v) := by
        dsimp only [g]
        rw [diagElem_conj_gen_ik R (by decide : 0 ≠ 2) (by decide : 2 ≠ 1) Nat.zero_ne_one v,
          diagElem_conj_gen_ki R (by decide : 0 ≠ 2) (by decide : 1 ≠ 2) Nat.zero_ne_one.symm v,
          hvu, hinv, weylElem_def]

/-- **Commutator Formula for Milnor's Symbol** (`Milnor, Corollary 8.3 & Lemma 9.6`): over any
commutative ring `R`, the Steinberg symbol `steinbergK2Symbol R u v` in
`PaperLib.Algebra.KTheory.SteinbergGroup R`
coincides with the commutator `⁅diagElem R (0 ≠ 1) u, diagElem R (0 ≠ 2) v⁆`. -/
theorem coe_steinbergK2Symbol_eq_commutator (R : Type*) [CommRing R] (u v : Rˣ) :
    (steinbergK2Symbol R u v : PaperLib.Algebra.KTheory.SteinbergGroup R) =
      ⁅diagElem R Nat.zero_ne_one u, diagElem R (by decide : 0 ≠ 2) v⁆ := by
  let g := diagElem R (by decide : 0 ≠ 2) v
  have hconj : g * diagElem R Nat.zero_ne_one u * g⁻¹ =
      diagElem R Nat.zero_ne_one (u * v) * (diagElem R Nat.zero_ne_one v)⁻¹ := by
    have hneg : (-1 : Rˣ) * v = -v := by simp
    calc
      g * diagElem R Nat.zero_ne_one u * g⁻¹
        = (g * weylElem R Nat.zero_ne_one u * g⁻¹) *
            (g * weylElem R Nat.zero_ne_one (-1) * g⁻¹) := by
          rw [diagElem_def]
          group
      _ = weylElem R Nat.zero_ne_one (u * v) * weylElem R Nat.zero_ne_one (-v) := by
          rw [diagElem_zero_two_conj_weylElem_zero_one R u v,
            diagElem_zero_two_conj_weylElem_zero_one R (-1) v, hneg]
      _ = diagElem R Nat.zero_ne_one (u * v) * (diagElem R Nat.zero_ne_one v)⁻¹ := by
          rw [← weylElem_inv R Nat.zero_ne_one v, diagElem_def, diagElem_def]
          group
  have hcomm_inv : ⁅g, diagElem R Nat.zero_ne_one u⁆ =
      diagElem R Nat.zero_ne_one (u * v) * (diagElem R Nat.zero_ne_one v)⁻¹ *
        (diagElem R Nat.zero_ne_one u)⁻¹ := by
    rw [commutatorElement_def, hconj]
  calc
    (steinbergK2Symbol R u v : PaperLib.Algebra.KTheory.SteinbergGroup R)
      = (diagElem R Nat.zero_ne_one (u * v) * (diagElem R Nat.zero_ne_one v)⁻¹ *
          (diagElem R Nat.zero_ne_one u)⁻¹)⁻¹ := by
        rw [coe_steinbergK2Symbol]
        group
    _ = ⁅g, diagElem R Nat.zero_ne_one u⁆⁻¹ := by rw [hcomm_inv]
    _ = ⁅diagElem R Nat.zero_ne_one u, g⁆ := commutatorElement_inv _ _

private lemma commutator_central_left_cancel {G : Type*} [Group G] {z x y : G}
    (hz : z ∈ Subgroup.center G) : ⁅z * x, y⁆ = ⁅x, y⁆ := by
  have hcomm : z * (x * y * x⁻¹) = x * y * x⁻¹ * z :=
    (Subgroup.mem_center_iff.mp hz (x * y * x⁻¹)).symm
  calc
    ⁅z * x, y⁆ = z * (x * y * x⁻¹) * z⁻¹ * y⁻¹ := by
      rw [commutatorElement_def]
      group
    _ = x * y * x⁻¹ * z * z⁻¹ * y⁻¹ := by rw [hcomm]
    _ = ⁅x, y⁆ := by
      rw [commutatorElement_def]
      group

private lemma commutator_central_right_cancel {G : Type*} [Group G] {z x y : G}
    (hz : z ∈ Subgroup.center G) : ⁅x, z * y⁆ = ⁅x, y⁆ := by
  rw [← commutatorElement_inv, commutator_central_left_cancel hz, commutatorElement_inv]

private lemma commutator_mul_left_of_central {G : Type*} [Group G] {a b y : G}
    (hby : ⁅b, y⁆ ∈ Subgroup.center G) : ⁅a * b, y⁆ = ⁅a, y⁆ * ⁅b, y⁆ := by
  have ha_comm : a * ⁅b, y⁆ = ⁅b, y⁆ * a := Subgroup.mem_center_iff.mp hby a
  have hcomm_ab : ⁅b, y⁆ * ⁅a, y⁆ = ⁅a, y⁆ * ⁅b, y⁆ :=
    (Subgroup.mem_center_iff.mp hby ⁅a, y⁆).symm
  calc
    ⁅a * b, y⁆ = (a * ⁅b, y⁆) * a⁻¹ * ⁅a, y⁆ := by
      simp only [commutatorElement_def]
      group
    _ = ⁅b, y⁆ * a * a⁻¹ * ⁅a, y⁆ := by rw [ha_comm]
    _ = ⁅b, y⁆ * ⁅a, y⁆ := by group
    _ = ⁅a, y⁆ * ⁅b, y⁆ := hcomm_ab

private lemma commutator_mul_right_of_central {G : Type*} [Group G] {x a b : G}
    (hxb : ⁅x, b⁆ ∈ Subgroup.center G) : ⁅x, a * b⁆ = ⁅x, a⁆ * ⁅x, b⁆ := by
  have ha_comm : a * ⁅x, b⁆ = ⁅x, b⁆ * a := Subgroup.mem_center_iff.mp hxb a
  calc
    ⁅x, a * b⁆ = ⁅x, a⁆ * (a * ⁅x, b⁆) * a⁻¹ := by
      simp only [commutatorElement_def]
      group
    _ = ⁅x, a⁆ * (⁅x, b⁆ * a) * a⁻¹ := by rw [ha_comm]
    _ = ⁅x, a⁆ * ⁅x, b⁆ := by group

/-- Left multiplicativity of `steinbergK2Symbol` over any commutative ring `R`. -/
theorem steinbergK2Symbol_mul_left (R : Type*) [CommRing R] (u₁ u₂ v : Rˣ) :
    steinbergK2Symbol R (u₁ * u₂) v = steinbergK2Symbol R u₁ v * steinbergK2Symbol R u₂ v := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_steinbergK2Symbol_eq_commutator, coe_steinbergK2Symbol_eq_commutator,
    coe_steinbergK2Symbol_eq_commutator]
  let c := diagElem R Nat.zero_ne_one u₁ * diagElem R Nat.zero_ne_one u₂ *
    (diagElem R Nat.zero_ne_one (u₁ * u₂))⁻¹
  have hc_center : c⁻¹ ∈ Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) := by
    apply Subgroup.inv_mem
    rw [← PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center R]
    exact diagElem_mul_defect_mem_ker R Nat.zero_ne_one u₁ u₂
  have hprod : diagElem R Nat.zero_ne_one (u₁ * u₂) =
      c⁻¹ * (diagElem R Nat.zero_ne_one u₁ * diagElem R Nat.zero_ne_one u₂) := by
    dsimp only [c]
    group
  have hcentral_u2 :
      ⁅diagElem R Nat.zero_ne_one u₂, diagElem R (by decide : 0 ≠ 2) v⁆ ∈
        Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) := by
    rw [← coe_steinbergK2Symbol_eq_commutator]
    simpa only [PaperLib.Algebra.KTheory.AlgebraicK2.subtype_apply] using
      PaperLib.Algebra.KTheory.AlgebraicK2.subtype_mem_center (steinbergK2Symbol R u₂ v)
  rw [hprod, commutator_central_left_cancel hc_center, commutator_mul_left_of_central hcentral_u2]

/-- Right multiplicativity of `steinbergK2Symbol` over any commutative ring `R`. -/
theorem steinbergK2Symbol_mul_right (R : Type*) [CommRing R] (u v₁ v₂ : Rˣ) :
    steinbergK2Symbol R u (v₁ * v₂) = steinbergK2Symbol R u v₁ * steinbergK2Symbol R u v₂ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_steinbergK2Symbol_eq_commutator, coe_steinbergK2Symbol_eq_commutator,
    coe_steinbergK2Symbol_eq_commutator]
  let d := diagElem R (by decide : 0 ≠ 2) v₁ * diagElem R (by decide : 0 ≠ 2) v₂ *
    (diagElem R (by decide : 0 ≠ 2) (v₁ * v₂))⁻¹
  have hd_center : d⁻¹ ∈ Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) := by
    apply Subgroup.inv_mem
    rw [← PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center R]
    exact diagElem_mul_defect_mem_ker R (by decide : 0 ≠ 2) v₁ v₂
  have hprod : diagElem R (by decide : 0 ≠ 2) (v₁ * v₂) =
      d⁻¹ * (diagElem R (by decide : 0 ≠ 2) v₁ * diagElem R (by decide : 0 ≠ 2) v₂) := by
    dsimp only [d]
    group
  have hcentral_v2 :
      ⁅diagElem R Nat.zero_ne_one u, diagElem R (by decide : 0 ≠ 2) v₂⁆ ∈
        Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) := by
    rw [← coe_steinbergK2Symbol_eq_commutator]
    simpa only [PaperLib.Algebra.KTheory.AlgebraicK2.subtype_apply] using
      PaperLib.Algebra.KTheory.AlgebraicK2.subtype_mem_center (steinbergK2Symbol R u v₂)
  rw [hprod, commutator_central_right_cancel hd_center, commutator_mul_right_of_central hcentral_v2]

/-- Covariant naturality of `steinbergK2Symbol` under any ring homomorphism `f : R →+* S` between
commutative rings. -/
theorem map_steinbergK2Symbol {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u v : Rˣ) :
    PaperLib.Algebra.KTheory.AlgebraicK2.map f (steinbergK2Symbol R u v) =
      steinbergK2Symbol S (Units.map (f : R →* S) u) (Units.map (f : R →* S) v) := by
  apply Subtype.ext
  rw [AlgebraicK2.subtype_map, coe_steinbergK2Symbol, coe_steinbergK2Symbol, map_mul,
    map_mul, map_inv, map_diagElem, map_diagElem, map_diagElem, ← map_mul (Units.map (f : R →* S))]

/-- **Milnor's Steinberg Identity in `AlgebraicK2 R`** (`Milnor, Lemma 9.8`): over any commutative
ring `R`, if `u, v : Rˣ` satisfy `(u : R) + (v : R) = 1`, then `steinbergK2Symbol R u v = 1`. -/
theorem steinbergK2Symbol_eq_one_of_add_eq_one (R : Type*) [CommRing R] {u v : Rˣ}
    (huv : (u : R) + (v : R) = 1) :
    steinbergK2Symbol R u v = 1 := by
  have hinv_sum : -(((u * v)⁻¹ : Rˣ) : R) = (-(u⁻¹ : Rˣ) : R) + (-(v⁻¹ : Rˣ) : R) := by
    have hmul : ((u * v : Rˣ) : R) * (((u⁻¹ : Rˣ) : R) + ((v⁻¹ : Rˣ) : R)) = 1 := by
      calc
        ((u * v : Rˣ) : R) * (((u⁻¹ : Rˣ) : R) + ((v⁻¹ : Rˣ) : R))
          = ((u : R) * (u⁻¹ : Rˣ)) * (v : R) + (u : R) * ((v : R) * (v⁻¹ : Rˣ)) := by
            rw [Units.val_mul]
            ring
        _ = (v : R) + (u : R) := by rw [Units.mul_inv, Units.mul_inv, one_mul, mul_one]
        _ = 1 := by rw [add_comm, huv]
    have hsum : ((u⁻¹ : Rˣ) : R) + ((v⁻¹ : Rˣ) : R) = (((u * v)⁻¹ : Rˣ) : R) := by
      calc
        ((u⁻¹ : Rˣ) : R) + ((v⁻¹ : Rˣ) : R)
          = (((u * v)⁻¹ : Rˣ) : R) * (((u * v : Rˣ) : R) * (((u⁻¹ : Rˣ) : R) + ((v⁻¹ : Rˣ) : R))) :=
            by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (((u * v)⁻¹ : Rˣ) : R) := by rw [hmul, mul_one]
    rw [← hsum]
    ring
  have hgen10 : ∀ a : Rˣ,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one.symm (-(a⁻¹ : Rˣ) : R) =
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one (-(a : R)) *
          weylElem R Nat.zero_ne_one a *
          IndexedSteinbergGroup.gen Nat.zero_ne_one (-(a : R)) := fun a ↦ by
    rw [weylElem_def, ← IndexedSteinbergGroup.gen_inv Nat.zero_ne_one (a : R)]
    group
  have hleft_alg : ((u * v : Rˣ) : R) + -(u : R) = -((u : R) * 1 * (u : R)) := by
    rw [Units.val_mul]
    linear_combination (u : R) * huv
  have hmid_alg : -(u : R) + -(v : R) = ((-1 : Rˣ) : R) := by
    rw [Units.val_neg, Units.val_one]
    linear_combination -huv
  have hright_alg : -(v : R) + ((u * v : Rˣ) : R) = -((v : R) * (v : R)) := by
    rw [Units.val_mul]
    linear_combination (v : R) * huv
  have hshift_left :
      IndexedSteinbergGroup.gen Nat.zero_ne_one (-((u : R) * 1 * (u : R))) *
          weylElem R Nat.zero_ne_one u =
        weylElem R Nat.zero_ne_one u *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one.symm 1 := by
    rw [← weylElem_conj_gen_ji R Nat.zero_ne_one u 1, inv_mul_cancel_right]
  have hshift_right :
      weylElem R Nat.zero_ne_one v *
          IndexedSteinbergGroup.gen Nat.zero_ne_one (-((v : R) * (v : R))) =
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one.symm 1 *
          weylElem R Nat.zero_ne_one v := by
    have hv_cancel : -((v⁻¹ : Rˣ) * -((v : R) * (v : R)) * (v⁻¹ : Rˣ)) = (1 : R) := by
      calc
        -((v⁻¹ : Rˣ) * -((v : R) * (v : R)) * (v⁻¹ : Rˣ))
          = ((v⁻¹ : Rˣ) * (v : R)) * ((v : R) * (v⁻¹ : Rˣ)) := by ring
        _ = 1 := by rw [Units.inv_mul, Units.mul_inv, mul_one]
    have hconj := weylElem_conj_gen_ij R Nat.zero_ne_one v (-((v : R) * (v : R)))
    rw [hv_cancel] at hconj
    rw [← hconj]
    group
  have hmid_weyl :
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one.symm 1 *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one ((-1 : Rˣ) : R) *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one.symm 1 =
        weylElem R Nat.zero_ne_one (-1) := by
    have hsym := weylElem_symm R Nat.zero_ne_one (-1)
    rw [weylElem_def] at hsym
    simpa using hsym
  have hweyl_uv : weylElem R Nat.zero_ne_one (u * v) =
      weylElem R Nat.zero_ne_one u * weylElem R Nat.zero_ne_one (-1) *
        weylElem R Nat.zero_ne_one v := by
    calc
      weylElem R Nat.zero_ne_one (u * v)
        = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one ((u * v : Rˣ) : R) *
            (IndexedSteinbergGroup.gen Nat.zero_ne_one.symm (-(u⁻¹ : Rˣ) : R) *
              IndexedSteinbergGroup.gen Nat.zero_ne_one.symm (-(v⁻¹ : Rˣ) : R)) *
            IndexedSteinbergGroup.gen Nat.zero_ne_one ((u * v : Rˣ) : R) := by
          rw [weylElem_def, hinv_sum, ← PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen]
      _ = (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one ((u * v : Rˣ) : R) *
              PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one (-(u : R))) *
            weylElem R Nat.zero_ne_one u *
            (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one (-(u : R)) *
              PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one (-(v : R))) *
            (weylElem R Nat.zero_ne_one v *
              (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one (-(v : R)) *
                IndexedSteinbergGroup.gen Nat.zero_ne_one ((u * v : Rˣ) : R))) := by
          rw [hgen10 u, hgen10 v]
          group
      _ = (IndexedSteinbergGroup.gen Nat.zero_ne_one (-((u : R) * 1 * (u : R))) *
              weylElem R Nat.zero_ne_one u) *
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one ((-1 : Rˣ) : R) *
            (weylElem R Nat.zero_ne_one v *
              IndexedSteinbergGroup.gen Nat.zero_ne_one (-((v : R) * (v : R)))) := by
          rw [PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen, hleft_alg,
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen, hmid_alg,
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen, hright_alg]
      _ = weylElem R Nat.zero_ne_one u *
            (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one.symm 1 *
              PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one ((-1 : Rˣ) : R) *
              PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen Nat.zero_ne_one.symm 1) *
            weylElem R Nat.zero_ne_one v := by
          rw [hshift_left, hshift_right]
          group
      _ = weylElem R Nat.zero_ne_one u * weylElem R Nat.zero_ne_one (-1) *
            weylElem R Nat.zero_ne_one v := by rw [hmid_weyl]
  apply Subtype.ext
  rw [Subgroup.coe_one, coe_steinbergK2Symbol, diagElem_def, diagElem_def, diagElem_def, hweyl_uv]
  group

/-- **Milnor's Theorem** (`Milnor, Theorem 9.8`): over any field `F`, `steinbergK2Symbol F` is a
Steinberg symbol `Fˣ → Fˣ → PaperLib.Algebra.KTheory.AlgebraicK2 F`. -/
theorem isSteinbergSymbol_steinbergK2Symbol (F : Type*) [Field F] :
    TauCeti.IsSteinbergSymbol (steinbergK2Symbol F) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨steinbergK2Symbol_mul_left F, steinbergK2Symbol_mul_right F, fun a h ↦ ?_⟩
  apply steinbergK2Symbol_eq_one_of_add_eq_one F
  simp only [Units.val_mk0, add_sub_cancel]

/-- **Milnor–Matsumoto Comparison Homomorphism**: the canonical additive group homomorphism
`TauCeti.MilnorKGroup F 2 →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` sending `{a, b}` to
`Additive.ofMul (steinbergK2Symbol F a b)`. -/
@[expose]
noncomputable def milnorToAlgebraicK2Hom (F : Type*) [Field F] :
    TauCeti.MilnorKGroup F 2 →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  (TauCeti.milnorKTwoHomEquiv F (PaperLib.Algebra.KTheory.AlgebraicK2 F)).symm
    ⟨steinbergK2Symbol F, isSteinbergSymbol_steinbergK2Symbol F⟩

/-- Unfolding of `milnorToAlgebraicK2Hom F` via `TauCeti.milnorKTwoHomEquiv`. -/
theorem milnorToAlgebraicK2Hom_def (F : Type*) [Field F] :
    milnorToAlgebraicK2Hom F =
      (TauCeti.milnorKTwoHomEquiv F (PaperLib.Algebra.KTheory.AlgebraicK2 F)).symm
        ⟨steinbergK2Symbol F, isSteinbergSymbol_steinbergK2Symbol F⟩ :=
  rfl

/-- Evaluation of `milnorToAlgebraicK2Hom F` on a degree-`2` Milnor symbol `{a, b}`. -/
@[simp]
theorem milnorToAlgebraicK2Hom_milnorSymbolTwo (F : Type*) [Field F] (a b : Fˣ) :
    milnorToAlgebraicK2Hom F (TauCeti.milnorSymbolTwo F a b) =
      Additive.ofMul (steinbergK2Symbol F a b) :=
  TauCeti.milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo F _ a b

/-- Pulling back `TauCeti.milnorSymbolTwo L` along a field homomorphism `φ : F →+* L` yields a
Steinberg symbol on `Fˣ`. -/
theorem isSteinbergSymbol_milnorSymbolTwo_map {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    TauCeti.IsSteinbergSymbol (fun a b : Fˣ ↦
      Multiplicative.ofAdd
        (TauCeti.milnorSymbolTwo L (Units.map (φ : F →* L) a) (Units.map (φ : F →* L) b))) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · rw [map_mul, TauCeti.milnorSymbolTwo_mul_left, ofAdd_add]
  · rw [map_mul, TauCeti.milnorSymbolTwo_mul_right, ofAdd_add]
  · have hL : (1 : L) - (Units.map (φ : F →* L) a : L) ≠ 0 := by
      have hmap : (1 : L) - (Units.map (φ : F →* L) a : L) = φ ((1 : F) - a) := by
        rw [map_sub, map_one]
        rfl
      rw [hmap]
      exact (map_ne_zero_iff φ φ.injective).mpr h
    have hunit : Units.map (φ : F →* L) (Units.mk0 ((1 : F) - a) h) =
        Units.mk0 ((1 : L) - (Units.map (φ : F →* L) a : L)) hL := by
      ext
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, map_sub, map_one]
    rw [hunit, TauCeti.milnorSymbolTwo_steinberg L (Units.map (φ : F →* L) a) hL, ofAdd_zero]

/-- Covariant pushforward homomorphism `TauCeti.MilnorKGroup F 2 →+ TauCeti.MilnorKGroup L 2`
induced by a field homomorphism `φ : F →+* L`. -/
@[expose]
noncomputable def milnorKTwoMap {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    TauCeti.MilnorKGroup F 2 →+ TauCeti.MilnorKGroup L 2 where
  toFun x :=
    Multiplicative.toAdd (Additive.toMul
      ((TauCeti.milnorKTwoHomEquiv F (Multiplicative (TauCeti.MilnorKGroup L 2))).symm
        ⟨_, isSteinbergSymbol_milnorSymbolTwo_map φ⟩ x))
  map_zero' := by simp
  map_add' x y := by simp [toMul_add, toAdd_mul]

/-- Explicit evaluation formula for `milnorKTwoMap` via the universal Steinberg property. -/
theorem milnorKTwoMap_def {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (x : TauCeti.MilnorKGroup F 2) :
    milnorKTwoMap φ x =
      Multiplicative.toAdd (Additive.toMul
        ((TauCeti.milnorKTwoHomEquiv F (Multiplicative (TauCeti.MilnorKGroup L 2))).symm
          ⟨_, isSteinbergSymbol_milnorSymbolTwo_map φ⟩ x)) :=
  rfl

/-- `milnorKTwoMap φ` sends `{a, b}` to `{φ(a), φ(b)}`. -/
@[simp]
theorem milnorKTwoMap_milnorSymbolTwo {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (a b : Fˣ) :
    milnorKTwoMap φ (TauCeti.milnorSymbolTwo F a b) =
      TauCeti.milnorSymbolTwo L (Units.map (φ : F →* L) a) (Units.map (φ : F →* L) b) := by
  rw [milnorKTwoMap_def, TauCeti.milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo, toMul_ofMul,
    toAdd_ofAdd]

/-- Naturality of the Milnor–Matsumoto comparison homomorphism under any field homomorphism
`φ : F →+* L`. -/
theorem milnorToAlgebraicK2Hom_comp_milnorKTwoMap {F L : Type*} [Field F] [Field L]
    (φ : F →+* L) :
    (MonoidHom.toAdditive (AlgebraicK2.map φ)).comp (milnorToAlgebraicK2Hom F) =
      (milnorToAlgebraicK2Hom L).comp (milnorKTwoMap φ) := by
  refine milnorKTwo_hom_ext fun a b ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, milnorToAlgebraicK2Hom_milnorSymbolTwo,
    milnorKTwoMap_milnorSymbolTwo, milnorToAlgebraicK2Hom_milnorSymbolTwo]
  exact congrArg Additive.ofMul (map_steinbergK2Symbol φ a b)

/-- Pointwise naturality of `milnorToAlgebraicK2Hom` along a field homomorphism `φ : F →+* L`. -/
@[simp]
theorem milnorToAlgebraicK2Hom_milnorKTwoMap {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (x : TauCeti.MilnorKGroup F 2) :
    milnorToAlgebraicK2Hom L (milnorKTwoMap φ x) =
      MonoidHom.toAdditive (AlgebraicK2.map φ) (milnorToAlgebraicK2Hom F x) :=
  (DFunLike.congr_fun (milnorToAlgebraicK2Hom_comp_milnorKTwoMap φ) x).symm

/-- Over every finite field `K`, the Milnor–Matsumoto comparison homomorphism
`milnorToAlgebraicK2Hom K` is identically zero. -/
theorem milnorToAlgebraicK2Hom_eq_zero_of_finite (K : Type*) [Field K] [Finite K] :
    milnorToAlgebraicK2Hom K = 0 := by
  have hsub : Subsingleton (TauCeti.MilnorKGroup K 2) :=
    subsingleton_milnorKGroup_two_of_finite K
  ext x
  rw [hsub.elim x 0, map_zero, AddMonoidHom.zero_apply]

/-- Over every finite field `K`, every Steinberg symbol `steinbergK2Symbol K u v` in
`PaperLib.Algebra.KTheory.AlgebraicK2 K` equals `1`. -/
theorem steinbergK2Symbol_eq_one_of_finite (K : Type*) [Field K] [Finite K] (u v : Kˣ) :
    steinbergK2Symbol K u v = 1 := by
  have hhom := DFunLike.congr_fun (milnorToAlgebraicK2Hom_eq_zero_of_finite K)
    (TauCeti.milnorSymbolTwo K u v)
  rw [milnorToAlgebraicK2Hom_milnorSymbolTwo, AddMonoidHom.zero_apply] at hhom
  exact ofMul_eq_zero.mp hhom

end SteinbergK2Symbol

end PaperLib.NumberTheory.Iwasawa.TameKernelSequence.SteinbergSymbolBridge
