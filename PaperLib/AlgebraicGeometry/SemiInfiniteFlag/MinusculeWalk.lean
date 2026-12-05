module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.KNOS
public import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DecoratedWalk

import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# Minuscule Orbits and Minuscule Reduced Alcove Paths

Develops minuscule parabolic coset theory and the minuscule reduced alcove path construction
attached to reduced words `ωx, ωy`:

1. **Minuscule orbits and minimal coset representatives**: uniqueness of `ϖ_k ∈ W • λ`, parabolic
   stabilizer `Stab_W(ϖ_k) = W_{J_k}`, minimal representative `x` (`x • ϖ_k = λ`), complementary
   `y` (`y * x = w_{J_k}`), and length additivity `ℓ(y * x) = ℓ(y) + ℓ(x)`.
2. **Minuscule reduced alcove path**: `minusculeAlcovePath`, proof that `Γ ∈ RAP(λ)`, and exact
   evaluation of its wall levels `(0, …, 0, 1, …, 1)` and colevels `(1, …, 1, 0, …, 0)`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.weylGroup_smul_fundamentalWeightBasis_eq_self_iff`,
  `existsUnique_fundamentalWeightBasis_of_isMinusculeWeight`,
  `existsUnique_minimal_weyl_of_isMinusculeWeight`, `length_mul_eq_add_of_intertwiningWeyl`
* `RootPairing.SemiInfiniteFlag.minusculeAlcovePath`, `minusculeAlcovePath_isAlcovePath`,
  `alcoveStepLevels_minusculeAlcovePath`, `alcoveStepCoLevels_minusculeAlcovePath`,
  `minusculeAlcovePath_isReduced`
-/

public section

namespace RootPairing.SemiInfiniteFlag


private lemma coroot'_negRoot {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (j : ι) (x : M) :
    P.coroot' (negRoot P j) x = -P.coroot' j x := by
  change P.toLinearMap x (P.coroot (negRoot P j)) = _; rw [coroot_negRoot, map_neg]; rfl

/-! ### 1. Minuscule orbits and minimal coset representatives -/

section MinusculeOrbit

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsRootSystem] (b : P.Base)

private lemma exists_posCoroot_sum (β : ι) (hβ : b.IsPos β) :
    ∃ f : ι → ℕ, P.coroot β = ∑ i ∈ b.support, f i • P.coroot i ∧
      ∀ k : b.support, P.coroot' β (b.fundamentalWeightBasis k) = (f k.1 : R) := by
  classical
  have : P.flip.IsReduced := P.flip_isReduced
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P.flip b.flip).mp
    (TauCeti.root_mem_posRootCone_of_mem_posRoots P.flip b.flip
      ((TauCeti.posRoots_flip P b).symm ▸ (TauCeti.mem_posRoots P b β).mpr hβ))
  have hf' : P.coroot β = ∑ i ∈ b.support, f i • P.coroot i := hf
  refine ⟨f, hf', fun k ↦ ?_⟩
  change P.toLinearMap (b.fundamentalWeightBasis k) (P.coroot β) = (f k.1 : R)
  rw [hf', map_sum, Finset.sum_eq_single k.1 (fun i hi hik ↦ by
    rw [map_nsmul, b.toLinearMap_fundamentalWeightBasis_coroot k ⟨i, hi⟩]
    simp [show k ≠ ⟨i, hi⟩ from fun h ↦ hik (congrArg Subtype.val h).symm])
    (fun hk ↦ (hk k.2).elim), map_nsmul, nsmul_eq_mul]; simp

private lemma exists_nat_coroot'_fundamentalWeightBasis (k : b.support) {β : ι} (hβ : b.IsPos β) :
    ∃ n : ℕ, P.coroot' β (b.fundamentalWeightBasis k) = (n : R) :=
  let ⟨f, _, hf⟩ := exists_posCoroot_sum P b β hβ; ⟨f k.1, hf k⟩

/-- For any positive root `β`, `⟨ϖ_k, β^∨⟩ = 0` iff `β ∈ b.leviPosRoots {i | i ≠ k}`. -/
theorem coroot'_fundamentalWeightBasis_eq_zero_iff_mem_leviPosRoots (k : b.support)
    {β : ι} (hβ : b.IsPos β) :
    P.coroot' β (b.fundamentalWeightBasis k) = 0 ↔ β ∈ b.leviPosRoots {i : b.support | i ≠ k} := by
  classical
  obtain ⟨f, hf, hfk0⟩ := exists_posCoroot_sum P b β hβ
  rw [b.mem_leviPosRoots, and_iff_right hβ,
    ← b.coroot_mem_span_int_iff_mem_leviSet (by rintro _ ⟨i, _, rfl⟩; exact i.2)]
  refine ⟨fun h0 ↦ ?_, Submodule.span_induction
    (p := fun y _ ↦ P.toLinearMap (b.fundamentalWeightBasis k) y = 0)
    (by rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; rw [b.toLinearMap_fundamentalWeightBasis_coroot]
        simp [hi.symm])
    (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1])⟩
  have hfk : f k.1 = 0 := by exact_mod_cast (hfk0 k).symm.trans h0
  rw [hf]; refine Submodule.sum_mem _ fun i hi ↦ ?_
  by_cases hik : i = k.1
  · simp [hik, hfk]
  · rw [← natCast_zsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨i, ⟨⟨i, hi⟩, fun h ↦ hik (congrArg Subtype.val h), rfl⟩, rfl⟩)

/-- For a minuscule `ϖ_k` and `β ∈ b.unipotentRadicalRoots {i | i ≠ k}`, `⟨ϖ_k, β^∨⟩ = 1`. -/
theorem coroot'_fundamentalWeightBasis_eq_one_of_mem_unipotentRadicalRoots {k : b.support}
    (hmin : P.IsMinusculeWeight (b.fundamentalWeightBasis k)) {β : ι}
    (hβ : β ∈ b.unipotentRadicalRoots {i : b.support | i ≠ k}) :
    P.coroot' β (b.fundamentalWeightBasis k) = 1 := by
  obtain ⟨hpos, hnlevi⟩ := b.mem_unipotentRadicalRoots.mp hβ
  have hne : P.coroot' β (b.fundamentalWeightBasis k) ≠ 0 := fun h0 ↦ hnlevi (b.mem_leviPosRoots.mp
    ((coroot'_fundamentalWeightBasis_eq_zero_iff_mem_leviPosRoots P b k hpos).mp h0)).2
  obtain ⟨n, hn⟩ := exists_nat_coroot'_fundamentalWeightBasis P b k hpos
  obtain ⟨z, hz1, hz⟩ := (P.isMinusculeWeight_iff.mp hmin) β
  have : z = (n : ℤ) := Int.cast_injective (α := R) (hz.symm.trans (by simpa using hn))
  have := abs_le.mp hz1; have : n ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hn)
  simpa [show n = 1 by omega] using hn

/-- The Weyl-group stabilizer of `ϖ_k` is the maximal parabolic subgroup `W_{J_k}`. -/
theorem weylGroup_smul_fundamentalWeightBasis_eq_self_iff (k : b.support) (w : P.weylGroup) :
    w • b.fundamentalWeightBasis k = b.fundamentalWeightBasis k ↔
      w ∈ (TauCeti.weylCoxeterSystem P b).parabolic {i : b.support | i ≠ k} := by
  classical
  set J : Set b.support := {i : b.support | i ≠ k}
  have hfix : ∀ x ∈ (TauCeti.weylCoxeterSystem P b).parabolic J,
      x • b.fundamentalWeightBasis k = b.fundamentalWeightBasis k := fun x hx ↦ by
    obtain ⟨ω, hω, rfl⟩ := (TauCeti.weylCoxeterSystem P b).exists_wordProd_eq_of_mem_parabolic hx
    clear hx; induction ω with
    | nil => simp
    | cons a ω ih =>
      rw [CoxeterSystem.wordProd_cons, mul_smul, TauCeti.weylCoxeterSystem_simple,
        ih fun i hi ↦ hω i (List.mem_cons_of_mem a hi)]
      change P.reflection a.1 _ = _; rw [b.reflection_fundamentalWeightBasis]
      simp [(hω a (by simp)).symm]
  refine ⟨fun hw ↦ ?_, hfix w⟩
  obtain ⟨⟨u, v⟩, ⟨hu, hv, hfac⟩, -⟩ :=
    b.existsUnique_mem_parabolic_mul_isMinimalRightCosetRep J w⁻¹
  have hv_fix : v⁻¹ • b.fundamentalWeightBasis k = b.fundamentalWeightBasis k := by
    rwa [show w = v⁻¹ * u⁻¹ by rw [← inv_inv w, hfac, mul_inv_rev], mul_smul,
      hfix u⁻¹ (inv_mem hu)] at hw
  have hv_pos : ∀ i ∈ b.support, b.IsPos (P.weylGroupToPerm v⁻¹ i) := fun i hi ↦ by
    by_cases hik : (⟨i, hi⟩ : b.support) = k
    · subst hik; by_contra hneg
      obtain ⟨n, hn⟩ := exists_nat_coroot'_fundamentalWeightBasis P b ⟨i, hi⟩
        ((isPos_negRoot_iff P b _).mpr hneg)
      have hcor1 : P.coroot' (P.weylGroupToPerm v⁻¹ i) (b.fundamentalWeightBasis ⟨i, hi⟩) = 1 :=
        (hv_fix ▸ P.coroot'_weylGroupToPerm_smul v⁻¹ i (b.fundamentalWeightBasis ⟨i, hi⟩)).trans
          (by simpa using b.toLinearMap_fundamentalWeightBasis_coroot ⟨i, hi⟩ ⟨i, hi⟩)
      rw [coroot'_negRoot, hcor1] at hn
      have : (-1 : ℤ) = (n : ℤ) := Int.cast_injective (α := R) (by simpa using hn); omega
    · exact (TauCeti.mem_posRoots P b _).mp ((b.isMinimalRightCosetRep_iff_pos.mp hv) ⟨i, hi⟩ hik)
  have hv_one : v⁻¹ = 1 := TauCeti.eq_one_of_mapsTo_posRoots (b := b) fun β hβ ↦ by
    rw [TauCeti.mem_posRoots] at hβ ⊢
    refine RootPairing.Base.IsPos.induction_on_add hβ
      (p := fun j ↦ b.IsPos (P.weylGroupToPerm v⁻¹ j)) hv_pos fun _ l _ hadd hj hl ↦ ?_
    rw [b.isPos_iff, b.height_add (P.root_weylGroupToPerm_eq_add v⁻¹ hadd)]
    have := b.isPos_iff.mp hj; have := b.isPos_iff.mp (hv_pos l hl); omega
  rw [show w = u⁻¹ by rw [← inv_inv w, hfac, mul_inv_rev, hv_one, one_mul]]; exact inv_mem hu

/-- For every nonzero minuscule weight `λ` of an irreducible root system, there exists a unique
`k : b.support` such that `b.fundamentalWeightBasis k ∈ W • λ`. -/
theorem existsUnique_fundamentalWeightBasis_of_isMinusculeWeight [P.IsIrreducible] [Nonempty ι]
    {lam : M} (hmin : P.IsMinusculeWeight lam) (hne : lam ≠ 0) :
    ∃! k : b.support, ∃ u : P.weylGroup, u • b.fundamentalWeightBasis k = lam := by
  classical
  obtain ⟨w, hdom⟩ := b.exists_weylGroup_smul_isDominantIntegral hmin.mem_weightLattice
  set mu := w • lam; have hmu_min : P.IsMinusculeWeight mu := hmin.weylGroup_smul w
  have hθ : P.coroot' b.flip.highestRoot mu = 1 :=
    ((b.isMinusculeWeight_iff_eq_zero_or_coroot'_highestRoot_flip_eq_one hdom).mp
      hmu_min).resolve_left fun h0 ↦ hne (by simpa [mu] using congrArg (w⁻¹ • ·) h0)
  have := P.flip_isReduced; obtain ⟨f, hf_pos, hθ_sum⟩ := b.flip.exists_root_highestRoot_eq_sum_nat
  choose g hg using fun i : b.support ↦ (b.isDominantIntegral_iff.mp hdom) i.1 i.2
  have hsum_nat : ∑ i : b.support, f i.1 * g i = 1 := Nat.cast_injective (R := R) <| by
    have hval : P.toLinearMap mu (P.coroot b.flip.highestRoot) = 1 := hθ
    rw [show P.coroot b.flip.highestRoot = ∑ i ∈ b.support, f i • P.coroot i from hθ_sum,
      map_sum, ← Finset.sum_coe_sort b.support] at hval
    rw [Nat.cast_sum, Nat.cast_one, ← hval]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_nsmul, Nat.cast_mul, nsmul_eq_mul]; exact congrArg ((f i.1 : R) * ·) (hg i).symm
  obtain ⟨k, -, hk_pos⟩ : ∃ k ∈ (Finset.univ : Finset b.support), 0 < f k.1 * g k := by
    by_contra! hall
    have : ∑ i : b.support, f i.1 * g i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by have := hall i (Finset.mem_univ i); omega
    omega
  have hfk := hf_pos k.1 k.2
  have hgk : g k = 1 := by
    have := Finset.single_le_sum (f := fun i : b.support ↦ f i.1 * g i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k); nlinarith
  have hgi0 : ∀ i : b.support, i ≠ k → g i = 0 := fun i hik ↦ by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : b.support ↦ f j.1 * g j)
      (Finset.subset_univ ({k, i} : Finset b.support)) fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair hik.symm, hsum_nat, hgk, mul_one] at hle; have := hf_pos i.1 i.2; nlinarith
  have hmu_eq : mu = b.fundamentalWeightBasis k := b.fundamentalWeightBasis.ext_elem fun i ↦ by
    rw [b.fundamentalWeightBasis_repr, Module.Basis.repr_self, Finsupp.single_apply, hg i]
    by_cases hik : k = i
    · subst hik; simp [hgk]
    · simp [hik, hgi0 i (Ne.symm hik)]
  refine ⟨k, ⟨w⁻¹, by rw [← hmu_eq, inv_smul_smul]⟩, fun k' ⟨u, hu⟩ ↦ ?_⟩
  have hsub : b.fundamentalWeightBasis k' - b.fundamentalWeightBasis k ∈ P.rootSpan ℤ := by
    have h := P.weylGroup_smul_sub_mem_rootSpan (w * u)
      (b.fundamentalWeightBasis_mem_weightLattice k')
    rw [mul_smul, hu, show w • lam = b.fundamentalWeightBasis k from hmu_eq] at h
    exact neg_mem_iff.mp (by simpa using h)
  exact b.fundamentalWeightBasis.injective
    (b.eq_of_isDominantIntegral_of_isMinusculeWeight_of_sub_mem_rootSpan
      (b.isDominantIntegral_fundamentalWeightBasis k')
      ((P.isMinusculeWeight_weylGroup_smul_iff u).mp (hu.symm ▸ hmin))
      (b.isDominantIntegral_fundamentalWeightBasis k) (hmu_eq ▸ hmu_min) hsub)

/-- Given `lam ∈ W • ϖ_k`, there is a unique `x ∈ W` with `x • ϖ_k = lam` and `x⁻¹ ∈ W^{J_k}`. -/
theorem existsUnique_minimal_weyl_of_isMinusculeWeight {k : b.support} {lam : M}
    (horb : ∃ u : P.weylGroup, u • b.fundamentalWeightBasis k = lam) :
    ∃! x : P.weylGroup, x • b.fundamentalWeightBasis k = lam ∧
      b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹ := by
  set J : Set b.support := {i : b.support | i ≠ k}; obtain ⟨w₀, hw₀⟩ := horb
  obtain ⟨⟨u, v⟩, ⟨hu, hv, hfac⟩, -⟩ :=
    b.existsUnique_mem_parabolic_mul_isMinimalRightCosetRep J w₀⁻¹
  have hv_smul : v⁻¹ • b.fundamentalWeightBasis k = lam := by
    rwa [show w₀ = v⁻¹ * u⁻¹ by rw [← inv_inv w₀, hfac, mul_inv_rev], mul_smul,
      (weylGroup_smul_fundamentalWeightBasis_eq_self_iff P b k u⁻¹).mpr (inv_mem hu)] at hw₀
  refine ⟨v⁻¹, ⟨hv_smul, by simpa using hv⟩, fun x ⟨hx_smul, hx_min⟩ ↦ ?_⟩
  have hmem := (weylGroup_smul_fundamentalWeightBasis_eq_self_iff P b k (v * x)).mp
    (by rw [mul_smul, hx_smul, ← hv_smul, smul_inv_smul])
  have hvx : x⁻¹ = v := congrArg Prod.snd
    ((b.existsUnique_mem_parabolic_mul_isMinimalRightCosetRep J x⁻¹).unique
      (y₁ := (1, x⁻¹)) (y₂ := ((v * x)⁻¹, v)) ⟨one_mem _, hx_min, (one_mul x⁻¹).symm⟩
      ⟨inv_mem hmem, hv, by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]⟩)
  rw [← inv_inv x, hvx]

/-- If `x⁻¹ ∈ W^{J_k}` and `w • ϖ_k = x • ϖ_k`, then `ℓ(x) ≤ ℓ(w)`. -/
theorem length_le_of_smul_fundamentalWeightBasis_eq {k : b.support} {x w : P.weylGroup}
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (heq : w • b.fundamentalWeightBasis k = x • b.fundamentalWeightBasis k) :
    (TauCeti.weylCoxeterSystem P b).length x ≤ (TauCeti.weylCoxeterSystem P b).length w := by
  have hmem := (weylGroup_smul_fundamentalWeightBasis_eq_self_iff P b k (x⁻¹ * w)).mp
    (by rw [mul_smul, heq, inv_smul_smul])
  have hlen := b.length_mul_of_isMinimalRightCosetRep (inv_mem hmem) hx_min
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one, CoxeterSystem.length_inv,
    CoxeterSystem.length_inv] at hlen; omega

/-- Length additivity `ℓ(y * x) = ℓ(y) + ℓ(x)` when `x⁻¹ ∈ W^{J_k}` and `y * x = w_{J_k}`. -/
theorem length_mul_eq_add_of_intertwiningWeyl {k : b.support} {x y : P.weylGroup}
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k}) :
    (TauCeti.weylCoxeterSystem P b).length (y * x) =
      (TauCeti.weylCoxeterSystem P b).length y + (TauCeti.weylCoxeterSystem P b).length x := by
  have hy_eq : y = b.intertwiningWeyl {i : b.support | i ≠ k} * x⁻¹ := by
    rw [← hyx, mul_assoc, mul_inv_cancel, mul_one]
  have hadd := b.length_add_length_intertwiningWeyl_mul hx_min
  rw [← hy_eq, CoxeterSystem.length_inv, ← b.length_intertwiningWeyl, ← hyx] at hadd; omega

end MinusculeOrbit

/-! ### 3. Minuscule reduced alcove path -/

section MinusculeRootSeqs

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

/-- The minuscule alcove path `Γ = (-β_1, …, -β_a, θ_1, …, θ_b)` attached to reduced expressions
`ωx, ωy`. -/
noncomputable def minusculeAlcovePath (ωx ωy : List b.support) : List ι :=
  (minusculePrefixRoots P b ωx).map (negRoot P) ++ minusculeSuffixRoots P b ωy

lemma minusculeAlcovePath_def (ωx ωy : List b.support) :
    minusculeAlcovePath P b ωx ωy =
      (minusculePrefixRoots P b ωx).map (negRoot P) ++ minusculeSuffixRoots P b ωy := (rfl)

@[simp] theorem length_minusculeAlcovePath (ωx ωy : List b.support) :
    (minusculeAlcovePath P b ωx ωy).length = ωx.length + ωy.length := by
  simp [minusculeAlcovePath_def]

theorem getElem_minusculeAlcovePath_left (ωx ωy : List b.support) {t : ℕ} (ht : t < ωx.length) :
    (minusculeAlcovePath P b ωx ωy)[t]'(by simp; omega) =
      negRoot P ((knosRootSeq P b ωx ωy)[t]'(by simp; omega)) := by
  simp only [minusculeAlcovePath_def, knosRootSeq_def]
  rw [List.getElem_append_left (by simp [ht]), List.getElem_append_left (by simp [ht]),
    List.getElem_map]

theorem getElem_minusculeAlcovePath_right (ωx ωy : List b.support) {t : ℕ}
    (ht₁ : ωx.length ≤ t) (ht₂ : t < ωx.length + ωy.length) :
    (minusculeAlcovePath P b ωx ωy)[t]'(by simp; omega) =
      (knosRootSeq P b ωx ωy)[t]'(by simp; omega) := by
  simp only [minusculeAlcovePath_def, knosRootSeq_def]
  rw [List.getElem_append_right (by simp [ht₁]), List.getElem_append_right (by simp [ht₁])]; simp

private lemma minusculePrefixRoots_mem_inversions_inv {ωx : List b.support}
    (hωx : (TauCeti.weylCoxeterSystem P b).IsReduced ωx) {t : ℕ} (ht : t < ωx.length) :
    (minusculePrefixRoots P b ωx)[t]'(by simp [ht]) ∈
      TauCeti.inversions P b ((TauCeti.weylCoxeterSystem P b).wordProd ωx)⁻¹ := by
  have hrange := b.range_reducedWordRoot_eq_inversions hωx.reverse
  rw [(TauCeti.weylCoxeterSystem P b).wordProd_reverse] at hrange; rw [← hrange]
  refine ⟨⟨ωx.length - 1 - t, by simp; omega⟩, ?_⟩
  rw [b.reducedWordRoot_def, getElem_minusculePrefixRoots]
  have hdrop : ωx.reverse.drop (ωx.length - 1 - t + 1) = (ωx.take t).reverse := by
    rw [List.drop_reverse]; congr 2; omega
  have hget : ωx.reverse[ωx.length - 1 - t]'(by simp; omega) = ωx[t]'ht := by
    rw [List.getElem_reverse]; congr 1; omega
  simp only [Fin.getElem_fin]
  rw [hdrop, (TauCeti.weylCoxeterSystem P b).wordProd_reverse, inv_inv, hget]

private lemma minusculeSuffixRoots_mem_inversions {ωy : List b.support}
    (hωy : (TauCeti.weylCoxeterSystem P b).IsReduced ωy) {d : ℕ} (hd : d < ωy.length) :
    (minusculeSuffixRoots P b ωy)[d]'(by simp [hd]) ∈
      TauCeti.inversions P b ((TauCeti.weylCoxeterSystem P b).wordProd ωy) := by
  rw [getElem_minusculeSuffixRoots, ← b.range_reducedWordRoot_eq_inversions hωy]
  exact ⟨⟨d, hd⟩, rfl⟩

/-- Every entry of `knosRootSeq P b ωx ωy` is a positive root when `ωx` and `ωy` are reduced. -/
theorem isPos_getElem_knosRootSeq {ωx ωy : List b.support}
    (hωx : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωy : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    {t : ℕ} (ht : t < (knosRootSeq P b ωx ωy).length) :
    b.IsPos ((knosRootSeq P b ωx ωy)[t]'ht) := by
  have hlen : t < ωx.length + ωy.length := by simpa using ht
  by_cases hlt : t < ωx.length
  · rw [show (knosRootSeq P b ωx ωy)[t]'ht = (minusculePrefixRoots P b ωx)[t]'(by simp [hlt]) by
      simp only [knosRootSeq_def]; rw [List.getElem_append_left (by simp [hlt])]]
    exact ((TauCeti.mem_inversions P b _ _).mp
      (minusculePrefixRoots_mem_inversions_inv P b hωx hlt)).1
  · rw [show (knosRootSeq P b ωx ωy)[t]'ht =
        (minusculeSuffixRoots P b ωy)[t - ωx.length]'(by simp; omega) by
      simp only [knosRootSeq_def]; rw [List.getElem_append_right (by simp; omega)]; simp]
    exact ((TauCeti.mem_inversions P b _ _).mp
      (minusculeSuffixRoots_mem_inversions P b hωy (by omega))).1

/-- In `minusculeAlcovePath P b ωx ωy`, step `t` is positive iff `ωx.length ≤ t`. -/
theorem isPos_getElem_minusculeAlcovePath_iff {ωx ωy : List b.support}
    (hωx : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωy : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    {t : ℕ} (ht : t < (minusculeAlcovePath P b ωx ωy).length) :
    b.IsPos ((minusculeAlcovePath P b ωx ωy)[t]'ht) ↔ ωx.length ≤ t := by
  rw [length_minusculeAlcovePath] at ht; by_cases hlt : t < ωx.length
  · rw [getElem_minusculeAlcovePath_left P b ωx ωy hlt, isPos_negRoot_iff]
    exact iff_of_false (not_not.mpr (isPos_getElem_knosRootSeq P b hωx hωy (by simp; omega)))
      (by omega)
  · rw [getElem_minusculeAlcovePath_right P b ωx ωy (by omega) ht]
    exact iff_of_true (isPos_getElem_knosRootSeq P b hωx hωy (by simp; omega)) (by omega)

private lemma inversions_subset_of_length_mul_eq_add {u v : P.weylGroup}
    (hlen : (TauCeti.weylCoxeterSystem P b).length (u * v) =
      (TauCeti.weylCoxeterSystem P b).length u + (TauCeti.weylCoxeterSystem P b).length v) :
    TauCeti.inversions P b v ⊆ TauCeti.inversions P b (u * v) ∧
      ∀ β ∈ TauCeti.inversions P b u, P.weylGroupToPerm v⁻¹ β ∈ TauCeti.inversions P b (u * v) := by
  have hcard : (TauCeti.inversions P b (u * v)).ncard =
      (TauCeti.inversions P b u).ncard + (TauCeti.inversions P b v).ncard := by
    simpa only [TauCeti.length_weylCoxeterSystem_eq] using hlen
  have hsub : TauCeti.inversions P b (u * v) ⊆ TauCeti.inversions P b v ∪
      P.weylGroupToPerm v⁻¹ '' TauCeti.inversions P b u := fun α hα ↦ by
    obtain ⟨hαpos, huv⟩ := (TauCeti.mem_inversions P b (u * v) α).mp hα
    rw [map_mul, Equiv.Perm.mul_apply] at huv
    by_cases hv : b.IsPos (P.weylGroupToPerm v α)
    · exact Or.inr ⟨_, (TauCeti.mem_inversions P b u _).mpr ⟨hv, huv⟩, by
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
    · exact Or.inl ((TauCeti.mem_inversions P b v α).mpr ⟨hαpos, hv⟩)
  have hle : (TauCeti.inversions P b v ∪ P.weylGroupToPerm v⁻¹ '' TauCeti.inversions P b u).ncard ≤
      (TauCeti.inversions P b v).ncard + (TauCeti.inversions P b u).ncard :=
    (Set.ncard_union_le _ _).trans_eq
      (by rw [Set.ncard_image_of_injective _ (P.weylGroupToPerm v⁻¹).injective])
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  exact ⟨fun _ h ↦ heq ▸ Set.mem_union_left _ h, fun _ h ↦ heq ▸ Set.mem_union_right _ ⟨_, h, rfl⟩⟩

/-- Every step root `γ` of `minusculeAlcovePath P b ωx ωy` satisfies `⟨λ, γ^∨⟩ = 1`. -/
theorem corootInt_minusculeAlcovePath_eq_one [P.IsRootSystem] {lam : M}
    (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup}
    (hx_smul : x • b.fundamentalWeightBasis k = lam)
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k}) {ωx ωy : List b.support}
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y)
    {t : ℕ} (ht : t < (minusculeAlcovePath P b ωx ωy).length) :
    AlcovePath.corootInt P ((minusculeAlcovePath P b ωx ωy)[t]'ht) lam = 1 := by
  have hmin_k := (P.isMinusculeWeight_weylGroup_smul_iff x).mp (hx_smul.symm ▸ hmin)
  obtain ⟨hsub_x, hsub_y⟩ := inversions_subset_of_length_mul_eq_add P b
    (length_mul_eq_add_of_intertwiningWeyl P b hx_min hyx)
  rw [hyx, b.inversions_intertwiningWeyl] at hsub_x hsub_y
  refine AlcovePath.corootInt_eq_of_eq P ?_
  rw [Int.cast_one, ← hx_smul]; rw [length_minusculeAlcovePath] at ht
  have hperm : ∀ η, P.weylGroupToPerm x (P.weylGroupToPerm x⁻¹ η) = η := fun η ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  by_cases hlt : t < ωx.length
  · rw [getElem_minusculeAlcovePath_left P b ωx ωy hlt]
    set β := (knosRootSeq P b ωx ωy)[t]'(by simp; omega)
    have hβ_inv : β ∈ TauCeti.inversions P b x⁻¹ := by
      rw [show β = (minusculePrefixRoots P b ωx)[t]'(by simp [hlt]) by
        simp only [β, knosRootSeq_def]; rw [List.getElem_append_left (by simp [hlt])], ← hωx_prod]
      exact minusculePrefixRoots_mem_inversions_inv P b hωx_red hlt
    have hxγ : P.weylGroupToPerm x (negRoot P (P.weylGroupToPerm x⁻¹ β)) = negRoot P β := by
      rw [weylGroupToPerm_negRoot, hperm]
    rw [← hxγ, P.coroot'_weylGroupToPerm_smul]
    refine coroot'_fundamentalWeightBasis_eq_one_of_mem_unipotentRadicalRoots P b hmin_k (hsub_x ?_)
    rw [TauCeti.mem_inversions, hxγ, isPos_negRoot_iff, isPos_negRoot_iff, not_not]
    exact ((TauCeti.mem_inversions P b x⁻¹ β).mp hβ_inv).symm
  · rw [getElem_minusculeAlcovePath_right P b ωx ωy (by omega) ht]
    set ζ := (knosRootSeq P b ωx ωy)[t]'(by simp; omega)
    have hζ_inv : ζ ∈ TauCeti.inversions P b y := by
      rw [show ζ = (minusculeSuffixRoots P b ωy)[t - ωx.length]'(by simp; omega) by
        simp only [ζ, knosRootSeq_def]; rw [List.getElem_append_right (by simp; omega)]; simp,
        ← hωy_prod]
      exact minusculeSuffixRoots_mem_inversions P b hωy_red (by omega)
    rw [← hperm ζ, P.coroot'_weylGroupToPerm_smul]
    exact coroot'_fundamentalWeightBasis_eq_one_of_mem_unipotentRadicalRoots P b hmin_k
      (hsub_y ζ hζ_inv)

end MinusculeRootSeqs

section AlcoveGeometry

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

include b in
private lemma weylGroup_mem_flip_affineWeylGroup (w : P.weylGroup) :
    ((w : P.Aut).weightEquiv).toAffineEquiv ∈ P.flip.affineWeylGroup := by
  obtain ⟨ω, -, rfl⟩ := (TauCeti.weylCoxeterSystem P b).exists_isReduced w
  induction ω with
  | nil => rw [CoxeterSystem.wordProd_nil]; convert one_mem P.flip.affineWeylGroup using 1; ext; rfl
  | cons a ω ih =>
    rw [CoxeterSystem.wordProd_cons, show (((((TauCeti.weylCoxeterSystem P b).simple a *
          (TauCeti.weylCoxeterSystem P b).wordProd ω : P.weylGroup) : P.Aut).weightEquiv
          ).toAffineEquiv) = P.flip.affineCoreflection a.1 (0 : ℤ) *
          ((((TauCeti.weylCoxeterSystem P b).wordProd ω : P.weylGroup) : P.Aut).weightEquiv
          ).toAffineEquiv by
      rw [Int.cast_zero, P.flip.affineCoreflection_zero]; ext x
      simp [TauCeti.weylCoxeterSystem_simple]; rfl]
    exact mul_mem (P.flip.affineCoreflection_mem_affineWeylGroup a.1 (0 : ℤ)) ih

private noncomputable def weylToAffine (w : P.weylGroup) : P.flip.affineWeylGroup :=
  ⟨((w : P.Aut).weightEquiv).toAffineEquiv, weylGroup_mem_flip_affineWeylGroup P b w⟩

private lemma weylToAffine_apply (w : P.weylGroup) (x : M) : (weylToAffine P b w).1 x = w • x := rfl

private lemma weylToAffine_one : weylToAffine P b 1 = 1 :=
  Subtype.ext (AffineEquiv.ext fun _ ↦ by simp [weylToAffine_apply])

private lemma weylToAffine_mul (u v : P.weylGroup) :
    weylToAffine P b (u * v) = weylToAffine P b u * weylToAffine P b v :=
  Subtype.ext (AffineEquiv.ext fun _ ↦ by simp [weylToAffine_apply, mul_smul])

private lemma affRootAct_weylToAffine_zero (w : P.weylGroup) (j : ι) :
    AffineCoxeter.affRootAct P.flip
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup (weylToAffine P b w).2) (j, 0) =
      (P.weylGroupToPerm w j, 0) := by
  refine AffineCoxeter.affRoot_eq_of_forall_sub_eq P.flip fun z ↦ ?_
  have h := AffineCoxeter.root'_affRootAct_sub P.flip
    (P.flip.affineWeylGroup_le_extendedAffineWeylGroup (weylToAffine P b w).2) (j, 0) (w⁻¹ • z)
  rw [show (weylToAffine P b w).1 (w⁻¹ • z) = z by rw [weylToAffine_apply, smul_inv_smul],
    Int.cast_zero, sub_zero] at h
  have hinv := P.coroot'_weylGroupToPerm_smul w j (w⁻¹ • z); rw [smul_inv_smul] at hinv
  dsimp only; rw [Int.cast_zero, sub_zero]; exact h.trans hinv.symm

private lemma affRootPerm_weylToAffine (w : P.weylGroup) (j : ι) :
    AlcovePath.affRootPerm P
      (P.flip.affineWeylGroup_le_extendedAffineWeylGroup (weylToAffine P b w).2) j =
      P.weylGroupToPerm w j := by
  have h := AlcovePath.affRootAct_fst_eq_affRootPerm P
    (P.flip.affineWeylGroup_le_extendedAffineWeylGroup (weylToAffine P b w).2) (j, 0)
  rw [affRootAct_weylToAffine_zero P b w j] at h; exact h.symm

variable [Nonempty ι]

private lemma weylToAffine_simple (i : b.support) :
    weylToAffine P b ((TauCeti.weylCoxeterSystem P b).simple i) =
      AffineCoxeter.affineSimpleRefl P.flip b.flip (some (b.flipSupportEquiv.symm i)) := by
  refine Subtype.ext (AffineEquiv.ext fun _ ↦ ?_)
  have hcoe : ((b.flipSupportEquiv.symm i : b.flip.support) : ι) = i := by
    simpa using (b.coe_flipSupportEquiv_apply (b.flipSupportEquiv.symm i)).symm
  rw [weylToAffine_apply, TauCeti.weylCoxeterSystem_simple, AffineCoxeter.coe_affineSimpleRefl,
    b.flip.affineWallReflection_some, hcoe]; rfl

private lemma weylToAffine_wordProd (ω : List b.support) :
    weylToAffine P b ((TauCeti.weylCoxeterSystem P b).wordProd ω) =
      AffineCoxeter.affineWordProd P.flip b.flip
        (ω.map fun i ↦ some (b.flipSupportEquiv.symm i)) := by
  induction ω with
  | nil => simp [weylToAffine_one]
  | cons a ω ih =>
    rw [CoxeterSystem.wordProd_cons, weylToAffine_mul, weylToAffine_simple, ih, List.map_cons,
      AffineCoxeter.affineWordProd_cons]

private lemma wordToAlcoveRootsFrom_weylToAffine (u : P.weylGroup) (ω : List b.support) :
    AlcovePath.wordToAlcoveRootsFrom P b (weylToAffine P b u)
      (ω.map fun i ↦ some (b.flipSupportEquiv.symm i)) =
    (List.finRange ω.length).map fun t ↦
      negRoot P (P.weylGroupToPerm (u * (TauCeti.weylCoxeterSystem P b).wordProd (ω.take t.1))
        (ω[t.1]'t.2).1) := by
  induction ω generalizing u with
  | nil => simp
  | cons a ω ih =>
    rw [List.map_cons, AlcovePath.wordToAlcoveRootsFrom_cons, ← weylToAffine_simple,
      ← weylToAffine_mul, ih]
    have hcoe : ((b.flipSupportEquiv.symm a : b.flip.support) : ι) = a := by
      simpa using (b.coe_flipSupportEquiv_apply (b.flipSupportEquiv.symm a)).symm
    have hhead : AlcovePath.affRootPerm P
        (P.flip.affineWeylGroup_le_extendedAffineWeylGroup (weylToAffine P b u).2)
        (AlcovePath.wallNegRoot P b (some (b.flipSupportEquiv.symm a))).1 =
        negRoot P (P.weylGroupToPerm u a.1) := by
      rw [AlcovePath.wallNegRoot_some, affRootPerm_weylToAffine P b u, hcoe,
        weylGroupToPerm_negRoot]
    refine List.ext_getElem (by simp) fun t _ _ ↦ ?_
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero, hhead, List.getElem_map, List.getElem_finRange,
        Fin.val_cast, List.take_zero, CoxeterSystem.wordProd_nil, mul_one]
    | succ t => simp [List.take_succ_cons, mul_assoc]

private lemma suffix_eq_wordToAlcoveRootsFrom {y : P.weylGroup} {ωy : List b.support}
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y) :
    minusculeSuffixRoots P b ωy =
      AlcovePath.wordToAlcoveRootsFrom P b (weylToAffine P b y⁻¹)
        (ωy.map fun i ↦ some (b.flipSupportEquiv.symm i)) := by
  rw [wordToAlcoveRootsFrom_weylToAffine]; refine List.ext_getElem (by simp) fun d hd₁ _ ↦ ?_
  rw [getElem_minusculeSuffixRoots, b.reducedWordRoot_def]
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.getElem_fin]
  have hd : d < ωy.length := by simpa using hd₁
  have hsplit : y = (TauCeti.weylCoxeterSystem P b).wordProd (ωy.take d) *
      (TauCeti.weylCoxeterSystem P b).simple (ωy[d]'hd) *
      (TauCeti.weylCoxeterSystem P b).wordProd (ωy.drop (d + 1)) := by
    rw [← hωy_prod]; conv_lhs => rw [show ωy = ωy.take d ++ ωy[d]'hd :: ωy.drop (d + 1) by
      rw [← List.drop_eq_getElem_cons hd, List.take_append_drop]]
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, mul_assoc]
  rw [show y⁻¹ * (TauCeti.weylCoxeterSystem P b).wordProd (ωy.take d) =
      ((TauCeti.weylCoxeterSystem P b).wordProd (ωy.drop (d + 1)))⁻¹ *
        (TauCeti.weylCoxeterSystem P b).simple (ωy[d]'hd) by
      rw [hsplit, mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
        CoxeterSystem.inv_simple],
    map_mul, Equiv.Perm.mul_apply, TauCeti.weylCoxeterSystem_simple,
    RootPairing.weylGroupToPerm_ofIdx_apply]
  change _ = negRoot P (P.weylGroupToPerm _ (negRoot P _))
  rw [weylGroupToPerm_negRoot, negRoot_negRoot]

private lemma prefix_eq_wordToAlcoveRootsFrom (ωx : List b.support) :
    (minusculePrefixRoots P b ωx).map (negRoot P) =
      AlcovePath.wordToAlcoveRootsFrom P b (weylToAffine P b 1)
        (ωx.map fun i ↦ some (b.flipSupportEquiv.symm i)) := by
  rw [wordToAlcoveRootsFrom_weylToAffine]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [minusculePrefixRoots_def]

variable [P.IsRootSystem] [P.IsIrreducible]

/-- For a minuscule fundamental weight `ϖ_k`, `A_∘ - ϖ_k = (b.longestKostantRep J_k)(A_∘)`. -/
theorem image_longestKostantRep_weightAlcove {k : b.support}
    (hmin : P.IsMinusculeWeight (b.fundamentalWeightBasis k)) :
    (fun x : M ↦ b.longestKostantRep {i : b.support | i ≠ k} • x) '' AlcovePath.weightAlcove P b =
      AlcovePath.weightAlcoveShift P b (-b.fundamentalWeightBasis k) := by
  set J : Set b.support := {i : b.support | i ≠ k}; set v := b.longestKostantRep J
  have hv_inv : v⁻¹ = b.intertwiningWeyl J := b.longestKostantRep_inv J
  have hlevi : ∀ {β}, b.IsPos β → β ∉ TauCeti.inversions P b v⁻¹ →
      P.coroot' β (b.fundamentalWeightBasis k) = 0 := fun hβ hnot ↦ by
    rw [hv_inv, b.inversions_intertwiningWeyl, b.mem_unipotentRadicalRoots] at hnot
    exact (coroot'_fundamentalWeightBasis_eq_zero_iff_mem_leviPosRoots P b k hβ).mpr
      (b.mem_leviPosRoots.mpr ⟨hβ, by_contra fun h ↦ hnot ⟨hβ, h⟩⟩)
  ext μ; simp only [Set.mem_image, AlcovePath.mem_weightAlcoveShift, sub_neg_eq_add]
  rw [show (∃ x ∈ AlcovePath.weightAlcove P b, v • x = μ) ↔ v⁻¹ • μ ∈ AlcovePath.weightAlcove P b
      from ⟨by rintro ⟨_, hx, rfl⟩; rwa [inv_smul_smul], fun h ↦ ⟨_, h, smul_inv_smul v μ⟩⟩,
    AlcovePath.mem_weightAlcove_iff_forall_isPos, AlcovePath.mem_weightAlcove_iff_forall_isPos]
  refine ⟨fun h β hβ ↦ ?_, fun h γ hγ ↦ ?_⟩
  · by_cases hinv : β ∈ TauCeti.inversions P b v⁻¹
    · have h1 := h (negRoot P (P.weylGroupToPerm v⁻¹ β))
        ((isPos_negRoot_iff P b _).mpr ((TauCeti.mem_inversions P b v⁻¹ β).mp hinv).2)
      rw [coroot'_negRoot, P.coroot'_weylGroupToPerm_smul] at h1
      rw [map_add, coroot'_fundamentalWeightBasis_eq_one_of_mem_unipotentRadicalRoots P b hmin
        (by rwa [hv_inv, b.inversions_intertwiningWeyl] at hinv)]
      exact ⟨by linarith, by linarith⟩
    · have h1 := h (P.weylGroupToPerm v⁻¹ β)
        (by_contra fun hneg ↦ hinv ((TauCeti.mem_inversions P b v⁻¹ β).mpr ⟨hβ, hneg⟩))
      rw [P.coroot'_weylGroupToPerm_smul] at h1; rwa [map_add, hlevi hβ hinv, add_zero]
  · set β := P.weylGroupToPerm v γ
    have hvβ : P.weylGroupToPerm v⁻¹ β = γ := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [show P.coroot' γ (v⁻¹ • μ) = P.coroot' β μ by
      have := P.coroot'_weylGroupToPerm_smul v⁻¹ β μ; rwa [hvβ] at this]
    by_cases hβ : b.IsPos β
    · have h1 := h β hβ
      rwa [map_add, hlevi hβ fun hi ↦ ((TauCeti.mem_inversions P b v⁻¹ β).mp hi).2 (hvβ.symm ▸ hγ),
        add_zero] at h1
    · have hinv : negRoot P β ∈ TauCeti.inversions P b v⁻¹ := by
        rw [TauCeti.mem_inversions, weylGroupToPerm_negRoot, hvβ, isPos_negRoot_iff,
          isPos_negRoot_iff]; exact ⟨hβ, not_not.mpr hγ⟩
      have h1 := h (negRoot P β) ((isPos_negRoot_iff P b β).mpr hβ)
      rw [map_add, coroot'_fundamentalWeightBasis_eq_one_of_mem_unipotentRadicalRoots P b hmin
        (by rwa [hv_inv, b.inversions_intertwiningWeyl] at hinv), coroot'_negRoot] at h1
      exact ⟨by linarith, by linarith⟩

private lemma image_constVAdd_yInv_weightAlcove {lam : M} (hmin : P.IsMinusculeWeight lam)
    {k : b.support} {x y : P.weylGroup} (hx_smul : x • b.fundamentalWeightBasis k = lam)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k}) :
    AffineEquiv.constVAdd R M lam '' ((weylToAffine P b y⁻¹).1 '' AlcovePath.weightAlcove P b) =
      (weylToAffine P b x).1 '' AlcovePath.weightAlcove P b := by
  rw [show y⁻¹ = x * b.longestKostantRep {i : b.support | i ≠ k} by
      rw [← b.intertwiningWeyl_inv, ← hyx, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul],
    weylToAffine_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Set.image_comp]
  have himg := image_longestKostantRep_weightAlcove P b
    ((P.isMinusculeWeight_weylGroup_smul_iff x).mp (hx_smul.symm ▸ hmin))
  change (weylToAffine P b (b.longestKostantRep {i : b.support | i ≠ k})).1 '' _ = _ at himg
  rw [himg, AlcovePath.weightAlcoveShift_def]
  ext ν; simp only [Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add, weylToAffine_apply]
  exact ⟨by rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
            exact ⟨z, hz, by rw [smul_add, smul_neg, hx_smul]; abel⟩,
    by rintro ⟨z, hz, rfl⟩
       exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, by rw [smul_add, smul_neg, hx_smul]; abel⟩⟩

variable [Archimedean R]

omit [P.IsRootSystem] in
private lemma alcoveStepLevelsFrom_weylToAffine (u : P.weylGroup) (ω : List b.support) :
    AlcovePath.alcoveStepLevelsFrom P b ((weylToAffine P b u).1 '' AlcovePath.weightAlcove P b)
      (AlcovePath.wordToAlcoveRootsFrom P b (weylToAffine P b u)
        (ω.map fun i ↦ some (b.flipSupportEquiv.symm i))) = List.replicate ω.length 0 := by
  induction ω generalizing u with
  | nil => simp
  | cons a ω ih =>
    rw [List.map_cons, AlcovePath.wordToAlcoveRootsFrom_cons, ← weylToAffine_simple,
      ← weylToAffine_mul]
    have hstep : AlcovePath.IsAlcoveStep P b
        ((weylToAffine P b u).1 '' AlcovePath.weightAlcove P b)
        ((weylToAffine P b (u * (TauCeti.weylCoxeterSystem P b).simple a)).1 ''
          AlcovePath.weightAlcove P b)
        (AlcovePath.affRootPerm P
          (P.flip.affineWeylGroup_le_extendedAffineWeylGroup (weylToAffine P b u).2)
          (AlcovePath.wallNegRoot P b (some (b.flipSupportEquiv.symm a))).1) 0 := by
      rw [weylToAffine_mul, weylToAffine_simple]
      refine (AlcovePath.isAlcoveStep_iff_exists_affineSimpleRefl P b _ _ _ _).mpr
        ⟨some (b.flipSupportEquiv.symm a), rfl, ?_⟩
      rw [AlcovePath.wallNegRoot_some, affRootAct_weylToAffine_zero P b u,
        affRootPerm_weylToAffine P b u]
    rw [AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hstep, ih]; simp [List.replicate_succ]

omit [P.IsRootSystem] in
private lemma prefix_isAlcovePathFrom {x : P.weylGroup} {ωx : List b.support}
    (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x) :
    AlcovePath.IsAlcovePathFrom P b (AlcovePath.weightAlcove P b)
      ((weylToAffine P b x).1 '' AlcovePath.weightAlcove P b)
      ((minusculePrefixRoots P b ωx).map (negRoot P)) := by
  have h := AlcovePath.isAlcovePathFrom_wordToAlcoveRootsFrom P b (weylToAffine P b 1)
    (ωx.map fun i ↦ some (b.flipSupportEquiv.symm i))
  rw [weylToAffine_one, one_mul, ← weylToAffine_wordProd, hωx_prod] at h
  rw [prefix_eq_wordToAlcoveRootsFrom, weylToAffine_one]; simpa using h

omit [P.IsRootSystem] in
private lemma suffix_isAlcovePathFrom {y : P.weylGroup} {ωy : List b.support}
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y) :
    AlcovePath.IsAlcovePathFrom P b ((weylToAffine P b y⁻¹).1 '' AlcovePath.weightAlcove P b)
      (AlcovePath.weightAlcove P b) (minusculeSuffixRoots P b ωy) := by
  have h := AlcovePath.isAlcovePathFrom_wordToAlcoveRootsFrom P b (weylToAffine P b y⁻¹)
    (ωy.map fun i ↦ some (b.flipSupportEquiv.symm i))
  rw [← weylToAffine_wordProd, hωy_prod, ← weylToAffine_mul, inv_mul_cancel, weylToAffine_one,
    ← suffix_eq_wordToAlcoveRootsFrom P b hωy_prod] at h; simpa using h

section MinusculePathLemmas

variable {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup}
  (hx_smul : x • b.fundamentalWeightBasis k = lam)
  (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
  (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k}) {ωx ωy : List b.support}
  (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
  (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x)
  (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
  (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y)

include hmin hx_smul hyx hωx_prod hωy_prod in
/-- Path validity for the minuscule alcove path: `minusculeAlcovePath P b ωx ωy ∈ AP(λ)`. -/
theorem minusculeAlcovePath_isAlcovePath :
    AlcovePath.IsAlcovePath P b lam (minusculeAlcovePath P b ωx ωy) := by
  rw [AlcovePath.isAlcovePath_def, minusculeAlcovePath_def]
  have hpath2 := (suffix_isAlcovePathFrom P b hωy_prod).image_constVAdd P b hmin.mem_weightLattice
  rw [image_constVAdd_yInv_weightAlcove P b hmin hx_smul hyx,
    ← AlcovePath.weightAlcoveShift_def] at hpath2
  exact (prefix_isAlcovePathFrom P b hωx_prod).append P b hpath2

include hmin hx_smul hx_min hyx hωx_red hωx_prod hωy_red hωy_prod in
/-- The affine wall levels of `minusculeAlcovePath P b ωx ωy` are `a` zeros followed by `b`
ones. -/
theorem alcoveStepLevels_minusculeAlcovePath :
    AlcovePath.alcoveStepLevels P b (minusculeAlcovePath P b ωx ωy) =
      List.replicate ωx.length 0 ++ List.replicate ωy.length 1 := by
  have hlev1 : AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b)
      ((minusculePrefixRoots P b ωx).map (negRoot P)) = List.replicate ωx.length 0 := by
    have h := alcoveStepLevelsFrom_weylToAffine P b 1 ωx
    rw [← prefix_eq_wordToAlcoveRootsFrom, weylToAffine_one] at h; simpa using h
  have hlev2 : AlcovePath.alcoveStepLevelsFrom P b
      ((weylToAffine P b y⁻¹).1 '' AlcovePath.weightAlcove P b)
      (minusculeSuffixRoots P b ωy) = List.replicate ωy.length 0 := by
    rw [suffix_eq_wordToAlcoveRootsFrom P b hωy_prod]; exact alcoveStepLevelsFrom_weylToAffine ..
  rw [AlcovePath.alcoveStepLevels_def, minusculeAlcovePath_def,
    AlcovePath.alcoveStepLevelsFrom_append P b (prefix_isAlcovePathFrom P b hωx_prod), hlev1,
    ← image_constVAdd_yInv_weightAlcove P b hmin hx_smul hyx,
    AlcovePath.alcoveStepLevelsFrom_image_constVAdd P b hmin.mem_weightLattice
      (suffix_isAlcovePathFrom P b hωy_prod), hlev2]
  congr 1; refine List.ext_getElem (by simp) fun d _ hd₂ ↦ ?_
  have hd : d < ωy.length := by simpa using hd₂
  simp only [List.getElem_zipWith, List.getElem_replicate, add_zero]
  rw [show (minusculeSuffixRoots P b ωy)[d]'(by simp [hd]) =
      (minusculeAlcovePath P b ωx ωy)[ωx.length + d]'(by simp; omega) by
    simp only [minusculeAlcovePath_def]; rw [List.getElem_append_right (by simp)]; simp]
  exact corootInt_minusculeAlcovePath_eq_one P b hmin hx_smul hx_min hyx hωx_red hωx_prod
    hωy_red hωy_prod (by simp; omega)

include hmin hx_smul hx_min hyx hωx_red hωx_prod hωy_red hωy_prod in
/-- The colevels of `minusculeAlcovePath P b ωx ωy` relative to `λ` are `a` ones followed by `b`
zeros. -/
theorem alcoveStepCoLevels_minusculeAlcovePath :
    AlcovePath.alcoveStepCoLevels P b lam (minusculeAlcovePath P b ωx ωy) =
      List.replicate ωx.length 1 ++ List.replicate ωy.length 0 := by
  have hlev := alcoveStepLevels_minusculeAlcovePath P b hmin hx_smul hx_min hyx
    hωx_red hωx_prod hωy_red hωy_prod
  refine List.ext_getElem (by simp) fun t ht₁ _ ↦ ?_
  rw [AlcovePath.getElem_alcoveStepCoLevels, corootInt_minusculeAlcovePath_eq_one P b hmin
    hx_smul hx_min hyx hωx_red hωx_prod hωy_red hωy_prod (by simpa using ht₁)]
  simp only [hlev]; by_cases hlt : t < ωx.length
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left (by simp [hlt])]; simp
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp

include hmin hx_smul hx_min hyx hωx_red hωx_prod hωy_red hωy_prod in
/-- Reducedness of the minuscule alcove path: `minusculeAlcovePath P b ωx ωy ∈ RAP(λ)`. -/
theorem minusculeAlcovePath_isReduced :
    AlcovePath.IsReducedAlcovePath P b lam (minusculeAlcovePath P b ωx ωy) := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  have hpath := minusculeAlcovePath_isAlcovePath P b hmin hx_smul hyx hωx_prod hωy_prod
  have hmin_k := (P.isMinusculeWeight_weylGroup_smul_iff x).mp (hx_smul.symm ▸ hmin)
  set g := AlcovePath.alcoveTranslation P b hmin.mem_weightLattice
  set x₀ := AffineCoxeter.alcoveBasepoint P.flip b.flip
  have hx₀_fund := AffineCoxeter.alcoveBasepoint_mem P.flip b.flip
  have hx₀ : x₀ ∈ AlcovePath.weightAlcove P b := AlcovePath.weightAlcove_def P b ▸ hx₀_fund
  have hsame_sep : AffineCoxeter.affineSepSet P.flip b.flip (g.1 x₀) =
      AffineCoxeter.affineSepSet P.flip b.flip (x₀ + lam) := by
    obtain ⟨y₀, hy₀, hy₀_eq⟩ : x₀ + lam ∈ g.1 '' AlcovePath.weightAlcove P b := by
      rw [AlcovePath.image_alcoveTranslation_weightAlcove, AlcovePath.mem_weightAlcoveShift]
      simpa using hx₀
    have hg_ext := P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2
    ext p; rw [AffineCoxeter.mem_affineSepSet_iff_lt_lt, AffineCoxeter.mem_affineSepSet_iff_lt_lt,
      ← hy₀_eq]; refine and_congr_right fun _ ↦ ?_
    set q := AffineCoxeter.affRootAct P.flip (inv_mem hg_ext) p
    have hq : AffineCoxeter.affRootAct P.flip hg_ext q = p := by
      dsimp only [q]; rw [← AffineCoxeter.affRootAct_symm_eq_inv]; exact Equiv.apply_symm_apply _ p
    have h1 := AffineCoxeter.root'_affRootAct_sub P.flip hg_ext q x₀
    have h2 := AffineCoxeter.root'_affRootAct_sub P.flip hg_ext q y₀; rw [hq] at h1 h2
    have hsame_q := ((RootPairing.mem_fundamentalAlcove_iff_of_mem hx₀_fund).mp
      (by rwa [← AlcovePath.weightAlcove_def]) (P.flip.reflectionPerm q.1 q.1) (-q.2)).1
    simp only [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg,
      neg_lt_neg_iff] at hsame_q
    exact ⟨fun _ ↦ by have := hsame_q.mpr (by linarith); linarith,
      fun _ ↦ by have := hsame_q.mp (by linarith); linarith⟩
  set J : Set b.support := {i : b.support | i ≠ k}
  set φ : ι → ι × ℤ := fun β ↦ (P.weylGroupToPerm x (negRoot P β),
    @ite ℤ (b.IsPos (P.weylGroupToPerm x (negRoot P β))) (Classical.propDecidable _) 0 (-1))
  have hφ_inj : Function.Injective φ := fun β₁ β₂ h ↦ negRoot_negRoot P β₁ ▸ negRoot_negRoot P β₂ ▸
    congrArg (negRoot P) ((P.weylGroupToPerm x).injective (congrArg Prod.fst h))
  have hbounds : ∀ α, (b.IsPos α → 0 < P.coroot' α x₀ ∧ P.coroot' α x₀ < 1) ∧
      (¬ b.IsPos α → -1 < P.coroot' α x₀ ∧ P.coroot' α x₀ < 0) := fun α ↦
    ⟨fun h ↦ (AlcovePath.mem_weightAlcove_iff_forall_isPos P b).mp hx₀ α h, fun h ↦ by
      have h' := (AlcovePath.mem_weightAlcove_iff_forall_isPos P b).mp hx₀ _
        ((isPos_negRoot_iff P b α).mpr h)
      rw [coroot'_negRoot] at h'; exact ⟨by linarith, by linarith⟩⟩
  have hcast : ∀ a b : ℤ, (a : R) < (b : R) → a < b := fun _ _ h ↦ by exact_mod_cast h
  have himg : φ '' b.unipotentRadicalRoots J =
      AffineCoxeter.affineSepSet P.flip b.flip (x₀ + lam) := by
    ext ⟨α, c⟩; rw [AffineCoxeter.mem_affineSepSet_iff_lt_lt]; refine ⟨?_, ?_⟩
    · rintro ⟨β, hβ, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hlam_val : P.coroot' (P.weylGroupToPerm x (negRoot P β)) lam = -1 := by
        rw [← hx_smul, P.coroot'_weylGroupToPerm_smul, coroot'_negRoot,
          coroot'_fundamentalWeightBasis_eq_one_of_mem_unipotentRadicalRoots P b hmin_k hβ]
      change ((_ : ℤ) : R) < P.coroot' _ x₀ ∧ P.coroot' _ (x₀ + lam) < ((_ : ℤ) : R)
      rw [map_add, hlam_val]; split_ifs with hpos
      · have := (hbounds _).1 hpos; simp only [Int.cast_zero]; exact ⟨by linarith, by linarith⟩
      · have := (hbounds _).2 hpos; simp only [Int.cast_neg, Int.cast_one]
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      change (c : R) < P.coroot' α x₀ at h1; change P.coroot' α (x₀ + lam) < (c : R) at h2
      rw [map_add] at h2; obtain ⟨z, hz1, hz⟩ := (P.isMinusculeWeight_iff.mp hmin) α
      have := abs_le.mp hz1; have : z < 0 := hcast z 0 (by push_cast; linarith)
      have hlam_val : P.coroot' α lam = -1 := by simpa [show z = -1 by omega] using hz
      set β := negRoot P (P.weylGroupToPerm x⁻¹ α)
      have hxβ : P.weylGroupToPerm x (negRoot P β) = α := by
        rw [negRoot_negRoot, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      have hϖ_val : P.coroot' β (b.fundamentalWeightBasis k) = 1 := by
        have h := P.coroot'_weylGroupToPerm_smul x (negRoot P β) (b.fundamentalWeightBasis k)
        rw [hxβ, hx_smul, hlam_val, coroot'_negRoot] at h; linarith
      have hβ_pos : b.IsPos β := by_contra fun hneg ↦ by
        obtain ⟨n, hn⟩ := exists_nat_coroot'_fundamentalWeightBasis P b k
          ((isPos_negRoot_iff P b β).mpr hneg)
        rw [coroot'_negRoot, hϖ_val] at hn
        have : (-1 : ℤ) = (n : ℤ) := Int.cast_injective (α := R) (by simpa using hn); omega
      refine ⟨β, b.mem_unipotentRadicalRoots.mpr ⟨hβ_pos, fun hlevi ↦ by
        have := (coroot'_fundamentalWeightBasis_eq_zero_iff_mem_leviPosRoots P b k hβ_pos).mpr
          (b.mem_leviPosRoots.mpr ⟨hβ_pos, hlevi⟩); linarith⟩, Prod.ext hxβ ?_⟩
      dsimp only [φ]; rw [hxβ]; split_ifs with hpos
      · have := (hbounds α).1 hpos
        have := hcast c 1 (by push_cast; linarith); have := hcast (-1) c (by push_cast; linarith)
        omega
      · have := (hbounds α).2 hpos
        have := hcast c 0 (by push_cast; linarith); have := hcast (-2) c (by push_cast; linarith)
        omega
  have halc_len : AffineCoxeter.alcoveLength P.flip b.flip g.1 = b.unipotentRadicalCard J := by
    rw [AffineCoxeter.alcoveLength_def, hsame_sep, ← himg, Set.ncard_image_of_injective _ hφ_inj,
      b.unipotentRadicalCard_def]
  rw [AlcovePath.isReducedAlcovePath_iff_isReduced P b hmin.mem_weightLattice ⟨_, hpath⟩,
    CoxeterSystem.IsReduced, AffineCoxeter.affineCoxeterSystem_wordProd,
    (AlcovePath.alcovePathEquivAffineWord P b hmin.mem_weightLattice ⟨_, hpath⟩).2,
    AffineCoxeter.length_affineCoxeterSystem, AlcovePath.length_alcovePathEquivAffineWord,
    halc_len, length_minusculeAlcovePath]
  have hadd := length_mul_eq_add_of_intertwiningWeyl P b hx_min hyx
  rw [hyx, b.length_intertwiningWeyl, ← hωx_prod, ← hωy_prod, hωx_red.eq, hωy_red.eq] at hadd; omega

end MinusculePathLemmas
end AlcoveGeometry

end RootPairing.SemiInfiniteFlag
