/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Profinite.FreeProduct

/-!
# Cyclic Free Pro-$\mathcal{C}$ Product Kernels and Nontrivial Witnesses

This module specializes the general wreath-product kernel structure theorems from
`PaperLib.GroupTheory.Profinite.FreeProduct` to binary free pro-$\mathcal{C}$ products of
finite cyclic groups $\mathbb{Z}/n\mathbb{Z}$ and $\mathbb{Z}/p\mathbb{Z}$, constructs active
realizations for every prime $p$, and provides nontrivial positive and negative separating
witnesses for the main pro-$\mathcal{C}$ predicates. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Cyclic specialization ($\mathbb{Z}/n\mathbb{Z}$ and prime $\mathbb{Z}/p\mathbb{Z}$)**:
   For an extension-closed variety $\mathcal{C}$ containing $\mathbb{Z}/p\mathbb{Z}$ and the free
   pro-$\mathcal{C}$ product $G = \mathbb{Z}/p\mathbb{Z} *^{\mathcal{C}} \mathbb{Z}/p\mathbb{Z}$:
   - the kernel of $\varphi_1 : G \to \mathbb{Z}/p\mathbb{Z}$ induced by $(\mathrm{id},
     \mathrm{id})$ is a free pro-$\mathcal{C}$ group of rank $p - 1$;
   - the kernel of $\varphi_2 : G \to \mathbb{Z}/p\mathbb{Z}$ induced by $(1, \mathrm{id})$
     is a free pro-$\mathcal{C}$ product of $p$ copies of $\mathbb{Z}/p\mathbb{Z}$.
   Moreover `PaperLib.ProfiniteGrp.exists_kernels_of_freeProCProduct_zmod_prime` constructs an
   active realization of $(G, \iota_1, \iota_2, \varphi_1, \varphi_2)$ for every prime $p$ and
   extension-closed variety $\mathcal{C}$ containing $\mathbb{Z}/p\mathbb{Z}$.
2. **Nontrivial positive and negative witnesses**:
   - `PaperLib.ProfiniteGrp.isProC_zmodProfiniteGrp_isPGroup` and
     `PaperLib.ProfiniteGrp.not_isProC_zmodProfiniteGrp_isPGroup_of_ne` for `IsProC`;
   - `PaperLib.ProfiniteGrp.not_isFreeProCGroupOfRank_one_zmodTwo` for `IsFreeProCGroupOfRank`;
   - `PaperLib.ProfiniteGrp.isBinaryFreeProCProduct_freeProC_two` and
     `PaperLib.ProfiniteGrp.not_isBinaryFreeProCProduct_zmodTwo_diag` for
     `IsBinaryFreeProCProduct`;
   - `PaperLib.ProfiniteGrp.isFreeProCProductOfFamily_freeProC` and
     `PaperLib.ProfiniteGrp.not_isFreeProCProductOfFamily_zmodTwo` for
     `IsFreeProCProductOfFamily`.

## Main definitions

* `PaperLib.ProfiniteGrp.zmodFiniteGrp`: the finite cyclic group $\mathbb{Z}/n\mathbb{Z}$ viewed in
  `FiniteGrp`.
* `PaperLib.ProfiniteGrp.zmodProfiniteGrp`: the discrete profinite cyclic group
  $\mathbb{Z}/n\mathbb{Z}$ viewed in `ProfiniteGrp`.
* `PaperLib.ProfiniteGrp.instFiniteZModProfiniteGrp`: scoped `Finite` instance on
  `PaperLib.ProfiniteGrp.zmodProfiniteGrp n`.

## Main results

* `PaperLib.ProfiniteGrp.card_zmodProfiniteGrp`, `PaperLib.ProfiniteGrp.isProC_zmodProfiniteGrp`:
  cardinality and pro-$\mathcal{C}$ membership of discrete finite cyclic groups.
* `PaperLib.ProfiniteGrp.kernels_of_freeProCProduct_zmod`,
  `PaperLib.ProfiniteGrp.kernels_of_freeProCProduct_zmod_prime`,
  `PaperLib.ProfiniteGrp.exists_kernels_of_freeProCProduct_zmod_prime`: cyclic and prime
  free pro-$\mathcal{C}$ product kernel structure theorems and active realizations.
* `PaperLib.ProfiniteGrp.isProC_zmodProfiniteGrp_isPGroup`,
  `PaperLib.ProfiniteGrp.not_isProC_zmodProfiniteGrp_isPGroup_of_ne`,
  `PaperLib.ProfiniteGrp.not_isFreeProCGroupOfRank_one_zmodTwo`,
  `PaperLib.ProfiniteGrp.isBinaryFreeProCProduct_freeProC_two`,
  `PaperLib.ProfiniteGrp.not_isBinaryFreeProCProduct_zmodTwo_diag`,
  `PaperLib.ProfiniteGrp.isFreeProCProductOfFamily_freeProC`,
  `PaperLib.ProfiniteGrp.not_isFreeProCProductOfFamily_zmodTwo`: positive and negative separating
  witnesses for pro-$\mathcal{C}$ properties and free pro-$\mathcal{C}$ products.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups* (2010), 2nd ed., Ergebnisse der Mathematik und
  ihrer Grenzgebiete. 3. Folge 40, Springer-Verlag, Berlin, Chapter 9,
  doi:10.1007/978-3-642-01642-4, ISBN 978-3-642-01641-7.
* J. S. Wilson, *Profinite Groups* (1998), London Mathematical Society Monographs, New Series 19,
  Clarendon Press, Oxford, ISBN 0-19-850082-3.

## Tags

profinite group, free pro-C product, cyclic group, kernel subgroup, wreath product, witness
-/

public section

open CategoryTheory

universe u

namespace PaperLib.ProfiniteGrp

open _root_.ProfiniteGrp (IsBinaryFreeProCProduct IsExtensionClosedVariety IsFreeProCGroupOfRank
  IsFreeProCProductOfFamily IsProC discreteFreeProCProduct discreteFreeProCProductInl
  discreteFreeProCProductInr hom_ext isBinaryFreeProCProduct_discreteFreeProCProduct
  isExtensionClosedVariety_isPGroup isFreeProCGroupOfRank_ker_diag
  isFreeProCProductOfFamily_fin_ker_snd isProC_iff_tauCeti isProC_ofFiniteGrp_iff isProC_prod
  kerProfiniteGrp of ofFiniteGrp ofHom trivialHom)

/-! ### 1. Specialization to Cyclic Groups `ℤ/nℤ` and Prime `ℤ/pℤ` -/

section ZModSpecialization

/-- The finite cyclic group `ℤ/nℤ` viewed as an object of `FiniteGrp`. -/
abbrev zmodFiniteGrp (n : ℕ) [NeZero n] : FiniteGrp.{0} :=
  FiniteGrp.of (Multiplicative (ZMod n))

/-- The finite cyclic group `ℤ/nℤ` viewed as a discrete profinite group in `ProfiniteGrp`. -/
abbrev zmodProfiniteGrp (n : ℕ) [NeZero n] : _root_.ProfiniteGrp.{0} :=
  ofFiniteGrp (zmodFiniteGrp n)

/-- Finiteness of the discrete profinite cyclic group `zmodProfiniteGrp n` (from which
`DiscreteTopology (zmodProfiniteGrp n)` follows automatically via `Finite.instDiscreteTopology`). -/
scoped instance instFiniteZModProfiniteGrp (n : ℕ) [NeZero n] : Finite (zmodProfiniteGrp n) :=
  show Finite (Multiplicative (ZMod n)) from inferInstance

/-- Cardinality of `zmodProfiniteGrp n` equals `n`. -/
@[scoped simp]
theorem card_zmodProfiniteGrp (n : ℕ) [NeZero n] : Nat.card (zmodProfiniteGrp n) = n := by
  change Nat.card (Multiplicative (ZMod n)) = n
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- `ℤ/nℤ` is pro-`C` whenever `ℤ/nℤ ∈ C` for an extension-closed variety `C`. -/
theorem isProC_zmodProfiniteGrp (n : ℕ) [NeZero n] {C : FiniteGrp.{0} → Prop}
    (hC : IsExtensionClosedVariety C) (hnC : C (zmodFiniteGrp n)) :
    IsProC C (zmodProfiniteGrp n) :=
  (isProC_ofFiniteGrp_iff hC (zmodFiniteGrp n)).mpr hnC

/-- For any positive integer `n` and extension-closed variety `C` containing `ℤ/nℤ`, in the free
pro-`C` product `G = ℤ/nℤ *^C ℤ/nℤ`:
1. the kernel of `φ₁` induced by `(id, id)` is a free pro-`C` group of rank `n - 1`;
2. the kernel of `φ₂` induced by `(1, id)` is a free pro-`C` product of `n` copies of `ℤ/nℤ`. -/
theorem kernels_of_freeProCProduct_zmod (n : ℕ) [NeZero n]
    (C : FiniteGrp.{0} → Prop) (hC : IsExtensionClosedVariety C)
    (hnC : C (zmodFiniteGrp n))
    (G : _root_.ProfiniteGrp.{0}) (ι₁ ι₂ : zmodProfiniteGrp n ⟶ G)
    (hG : IsBinaryFreeProCProduct C (zmodProfiniteGrp n) (zmodProfiniteGrp n) G ι₁ ι₂)
    (φ₁ φ₂ : G ⟶ zmodProfiniteGrp n)
    (hφ₁_left : ι₁ ≫ φ₁ = 𝟙 (zmodProfiniteGrp n))
    (hφ₁_right : ι₂ ≫ φ₁ = 𝟙 (zmodProfiniteGrp n))
    (hφ₂_left : ι₁ ≫ φ₂ = trivialHom (zmodProfiniteGrp n) (zmodProfiniteGrp n))
    (hφ₂_right : ι₂ ≫ φ₂ = 𝟙 (zmodProfiniteGrp n)) :
    IsFreeProCGroupOfRank C (n - 1) (kerProfiniteGrp φ₁) ∧
      IsFreeProCProductOfFamily C (fun _ : Fin n ↦ zmodProfiniteGrp n)
        (kerProfiniteGrp φ₂) := by
  have h1 := isFreeProCGroupOfRank_ker_diag hC (zmodProfiniteGrp n) hnC G ι₁ ι₂ hG φ₁
    hφ₁_left hφ₁_right
  have h2 := isFreeProCProductOfFamily_fin_ker_snd hC (zmodProfiniteGrp n) (zmodProfiniteGrp n)
    hnC G ι₁ ι₂ hG φ₂ hφ₂_left hφ₂_right
  rw [card_zmodProfiniteGrp n] at h1 h2
  exact ⟨h1, h2⟩

/-- **Main Theorem (Ribes–Zalesskii, Chapter 9)**: for a prime `p` and an extension-closed variety
`C` of finite groups with `ℤ/pℤ ∈ C`, in `G = ℤ/pℤ *^C ℤ/pℤ`:
1. the kernel of the epimorphism `φ₁ : G ⟶ ℤ/pℤ` induced by `(id, id)` is a free pro-`C` group of
   rank `p - 1`;
2. the kernel of the epimorphism `φ₂ : G ⟶ ℤ/pℤ` induced by `(1, id)` is a free pro-`C` product of
   `p` copies of `ℤ/pℤ`. -/
theorem kernels_of_freeProCProduct_zmod_prime (p : ℕ) [Fact p.Prime]
    (C : FiniteGrp.{0} → Prop) (hC : IsExtensionClosedVariety C)
    (hpC : C (zmodFiniteGrp p))
    (G : _root_.ProfiniteGrp.{0}) (ι₁ ι₂ : zmodProfiniteGrp p ⟶ G)
    (hG : IsBinaryFreeProCProduct C (zmodProfiniteGrp p) (zmodProfiniteGrp p) G ι₁ ι₂)
    (φ₁ φ₂ : G ⟶ zmodProfiniteGrp p)
    (hφ₁_left : ι₁ ≫ φ₁ = 𝟙 (zmodProfiniteGrp p))
    (hφ₁_right : ι₂ ≫ φ₁ = 𝟙 (zmodProfiniteGrp p))
    (hφ₂_left : ι₁ ≫ φ₂ = trivialHom (zmodProfiniteGrp p) (zmodProfiniteGrp p))
    (hφ₂_right : ι₂ ≫ φ₂ = 𝟙 (zmodProfiniteGrp p)) :
    IsFreeProCGroupOfRank C (p - 1) (kerProfiniteGrp φ₁) ∧
      IsFreeProCProductOfFamily C (fun _ : Fin p ↦ zmodProfiniteGrp p)
        (kerProfiniteGrp φ₂) :=
  kernels_of_freeProCProduct_zmod p C hC hpC G ι₁ ι₂ hG φ₁ φ₂
    hφ₁_left hφ₁_right hφ₂_left hφ₂_right

/-- Active existence witness: for every prime `p` and extension-closed variety `C` containing
`ℤ/pℤ`, a free pro-`C` product `G = ℤ/pℤ *^C ℤ/pℤ` together with its two epimorphisms `φ₁, φ₂`
exists and exhibits both kernel descriptions. -/
theorem exists_kernels_of_freeProCProduct_zmod_prime (p : ℕ) [Fact p.Prime]
    (C : FiniteGrp.{0} → Prop) (hC : IsExtensionClosedVariety C)
    (hpC : C (zmodFiniteGrp p)) :
    ∃ (G : _root_.ProfiniteGrp.{0}) (ι₁ ι₂ : zmodProfiniteGrp p ⟶ G)
      (φ₁ φ₂ : G ⟶ zmodProfiniteGrp p),
      IsBinaryFreeProCProduct C (zmodProfiniteGrp p) (zmodProfiniteGrp p) G ι₁ ι₂ ∧
      ι₁ ≫ φ₁ = 𝟙 (zmodProfiniteGrp p) ∧ ι₂ ≫ φ₁ = 𝟙 (zmodProfiniteGrp p) ∧
      ι₁ ≫ φ₂ = trivialHom (zmodProfiniteGrp p) (zmodProfiniteGrp p) ∧
      ι₂ ≫ φ₂ = 𝟙 (zmodProfiniteGrp p) ∧
      IsFreeProCGroupOfRank C (p - 1) (kerProfiniteGrp φ₁) ∧
      IsFreeProCProductOfFamily C (fun _ : Fin p ↦ zmodProfiniteGrp p)
        (kerProfiniteGrp φ₂) := by
  let 𝒞 := hC.toFiniteGroupClass (hC.punit hpC)
  let G := discreteFreeProCProduct 𝒞 (zmodProfiniteGrp p) (zmodProfiniteGrp p)
  let ι₁ := discreteFreeProCProductInl 𝒞 (zmodProfiniteGrp p) (zmodProfiniteGrp p)
  let ι₂ := discreteFreeProCProductInr 𝒞 (zmodProfiniteGrp p) (zmodProfiniteGrp p)
  have hG : IsBinaryFreeProCProduct C (zmodProfiniteGrp p) (zmodProfiniteGrp p) G ι₁ ι₂ :=
    isBinaryFreeProCProduct_discreteFreeProCProduct 𝒞 (zmodProfiniteGrp p) (zmodProfiniteGrp p)
  have hAproC : IsProC C (zmodProfiniteGrp p) := isProC_zmodProfiniteGrp p hC hpC
  let φ₁ := hG.desc hAproC (𝟙 (zmodProfiniteGrp p)) (𝟙 (zmodProfiniteGrp p))
  let φ₂ := hG.desc hAproC (trivialHom (zmodProfiniteGrp p) (zmodProfiniteGrp p))
    (𝟙 (zmodProfiniteGrp p))
  have hφ₁_left : ι₁ ≫ φ₁ = 𝟙 (zmodProfiniteGrp p) := hG.inl_comp_desc hAproC _ _
  have hφ₁_right : ι₂ ≫ φ₁ = 𝟙 (zmodProfiniteGrp p) := hG.inr_comp_desc hAproC _ _
  have hφ₂_left : ι₁ ≫ φ₂ = trivialHom (zmodProfiniteGrp p) (zmodProfiniteGrp p) :=
    hG.inl_comp_desc hAproC _ _
  have hφ₂_right : ι₂ ≫ φ₂ = 𝟙 (zmodProfiniteGrp p) := hG.inr_comp_desc hAproC _ _
  obtain ⟨hk1, hk2⟩ := kernels_of_freeProCProduct_zmod_prime p C hC hpC G ι₁ ι₂ hG φ₁ φ₂
    hφ₁_left hφ₁_right hφ₂_left hφ₂_right
  exact ⟨G, ι₁, ι₂, φ₁, φ₂, hG, hφ₁_left, hφ₁_right, hφ₂_left, hφ₂_right, hk1, hk2⟩

end ZModSpecialization

/-! ### 2. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private theorem isPGroup_zmodFiniteGrp_of_prime (p : ℕ) [hp : Fact p.Prime] :
    IsPGroup p (zmodFiniteGrp p) := by
  rw [IsPGroup.iff_card]
  refine ⟨1, ?_⟩
  rw [pow_one]
  exact card_zmodProfiniteGrp p

private theorem isPGroup_two_zmodFour : IsPGroup 2 (zmodFiniteGrp 4) := by
  rw [IsPGroup.iff_card]
  exact ⟨2, card_zmodProfiniteGrp 4⟩

private theorem nontrivial_zmodProfiniteGrp_of_prime (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (zmodProfiniteGrp p) := by
  have _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
  exact show Nontrivial (Multiplicative (ZMod p)) from inferInstance

private theorem ofHom_freeProC_map_finOne_comp {𝒞 : TauCeti.FiniteGroupClass.{u}}
    {H : _root_.ProfiniteGrp.{u}} {r : ℕ} (k : Fin r)
    {g : TauCeti.freeProC 𝒞 (ULift.{u} (Fin r)) →ₜ* H}
    {f : of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin 1))) ⟶ H}
    (hg : g (TauCeti.freeProC.of (ULift.up k)) =
      f (TauCeti.freeProC.of (ULift.up 0))) :
    ofHom (TauCeti.freeProC.map (C := 𝒞) fun _ : ULift.{u} (Fin 1) ↦ ULift.up k) ≫ ofHom g =
      f := by
  apply hom_ext
  apply TauCeti.freeProC.hom_ext
  rintro ⟨i⟩
  fin_cases i
  change g (TauCeti.freeProC.map _ (TauCeti.freeProC.of (ULift.up 0))) = _
  rw [TauCeti.freeProC.map_of, hg]
  rfl

private theorem freeProC_eval_of_finOne_comp {𝒞 : TauCeti.FiniteGroupClass.{u}}
    {H : _root_.ProfiniteGrp.{u}} {r : ℕ} (k : Fin r)
    {ψ : of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin r))) ⟶ H}
    {f : of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin 1))) ⟶ H}
    (hcomp : ofHom (TauCeti.freeProC.map (C := 𝒞) fun _ : ULift.{u} (Fin 1) ↦ ULift.up k) ≫ ψ =
      f) :
    ψ (TauCeti.freeProC.of (ULift.up k)) = f (TauCeti.freeProC.of (ULift.up 0)) := by
  have hk := congrArg
    (fun m : of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin 1))) ⟶ H ↦
      m (TauCeti.freeProC.of (ULift.up 0))) hcomp
  change ψ (TauCeti.freeProC.map (C := 𝒞)
      (fun _ : ULift.{u} (Fin 1) ↦ ULift.up k)
      (TauCeti.freeProC.of (ULift.up 0))) =
    f (TauCeti.freeProC.of (ULift.up 0)) at hk
  rwa [TauCeti.freeProC.map_of] at hk

/-- Positive nontrivial witness for `IsProC`: for any prime `p`, the nontrivial group `ℤ/pℤ` is
pro-`p`. -/
theorem isProC_zmodProfiniteGrp_isPGroup (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (zmodProfiniteGrp p) ∧
      IsProC (fun G : FiniteGrp.{0} ↦ IsPGroup p G) (zmodProfiniteGrp p) :=
  ⟨nontrivial_zmodProfiniteGrp_of_prime p,
    isProC_zmodProfiniteGrp p (isExtensionClosedVariety_isPGroup p)
      (isPGroup_zmodFiniteGrp_of_prime p)⟩

/-- Negative nontrivial witness for `IsProC`: for distinct primes `p ≠ q`, the nontrivial group
`ℤ/qℤ` is not pro-`p`. -/
theorem not_isProC_zmodProfiniteGrp_isPGroup_of_ne (p q : ℕ) [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hne : p ≠ q) :
    Nontrivial (zmodProfiniteGrp q) ∧
      ¬ IsProC (fun G : FiniteGrp.{0} ↦ IsPGroup p G) (zmodProfiniteGrp q) := by
  refine ⟨nontrivial_zmodProfiniteGrp_of_prime q, fun hpro ↦ ?_⟩
  have hpq : IsPGroup p (zmodFiniteGrp q) :=
    (isProC_ofFiniteGrp_iff (isExtensionClosedVariety_isPGroup p) (zmodFiniteGrp q)).mp hpro
  rw [IsPGroup.iff_card] at hpq
  rcases hpq with ⟨k, hk⟩
  have hqcard : Nat.card (zmodFiniteGrp q) = q := card_zmodProfiniteGrp q
  rw [hqcard] at hk
  have hdvd : q ∣ p := hq.out.dvd_of_dvd_pow (by rw [← hk])
  exact hne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd).symm

/-- Negative nontrivial witness for `IsFreeProCGroupOfRank`: `ℤ/2ℤ` is a nontrivial pro-`2` group
yet is not a free pro-`2` group of rank `1`, because its 2-torsion prevents lifting the generator
to an element of order `4` in `ℤ/4ℤ`. -/
theorem not_isFreeProCGroupOfRank_one_zmodTwo :
    IsProC (fun G : FiniteGrp.{0} ↦ IsPGroup 2 G) (zmodProfiniteGrp 2) ∧
      ¬ IsFreeProCGroupOfRank (fun G : FiniteGrp.{0} ↦ IsPGroup 2 G) 1 (zmodProfiniteGrp 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(isProC_zmodProfiniteGrp_isPGroup 2).2, fun ⟨_, ι, huniv⟩ ↦ ?_⟩
  have h4pro : IsProC (fun G : FiniteGrp.{0} ↦ IsPGroup 2 G) (zmodProfiniteGrp 4) :=
    isProC_zmodProfiniteGrp 4 (isExtensionClosedVariety_isPGroup 2) isPGroup_two_zmodFour
  let g4 : zmodProfiniteGrp 4 := Multiplicative.ofAdd (1 : ZMod 4)
  obtain ⟨φ, hφ, _⟩ := huniv h4pro (fun _ ↦ g4)
  have hsq1 : (ι 0) ^ 2 = 1 := by
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [sq]
    let x : Multiplicative (ZMod 2) := ι 0
    have hmul : x * x = 1 := by
      apply (Multiplicative.toAdd (α := ZMod 2)).injective
      rw [toAdd_mul, toAdd_one]
      exact h2 (Multiplicative.toAdd x)
    exact hmul
  have hsq4 : φ (ι 0) ^ 2 = 1 := by rw [← map_pow, hsq1, map_one]
  rw [hφ 0] at hsq4
  have hne : g4 ^ 2 ≠ 1 := fun h ↦ by
    rw [sq] at h
    have h' : (Multiplicative.ofAdd (1 : ZMod 4)) * (Multiplicative.ofAdd (1 : ZMod 4)) = 1 := h
    have h'' := congrArg (Multiplicative.toAdd (α := ZMod 4)) h'
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at h''
    exact (by decide : (1 : ZMod 4) + 1 ≠ 0) h''
  exact hne hsq4

/-- Positive nontrivial witness for `IsBinaryFreeProCProduct`: the free pro-`C` group of rank `2`
is the binary free pro-`C` product of two copies of the free pro-`C` group of rank `1`. -/
theorem isBinaryFreeProCProduct_freeProC_two (𝒞 : TauCeti.FiniteGroupClass.{u}) :
    let F1 := of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin 1)))
    let F2 := of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin 2)))
    let ι₁ : F1 ⟶ F2 := ofHom
      (TauCeti.freeProC.map (C := 𝒞) fun _ : ULift.{u} (Fin 1) ↦ ULift.up (0 : Fin 2))
    let ι₂ : F1 ⟶ F2 := ofHom
      (TauCeti.freeProC.map (C := 𝒞) fun _ : ULift.{u} (Fin 1) ↦ ULift.up (1 : Fin 2))
    IsBinaryFreeProCProduct (fun G : FiniteGrp.{u} ↦ 𝒞.mem G) F1 F1 F2 ι₁ ι₂ := by
  intro F1 F2 ι₁ ι₂
  refine ⟨(isProC_iff_tauCeti 𝒞 F2).mpr (TauCeti.isProC_freeProC 𝒞 _), fun H hH f₁ f₂ ↦ ?_⟩
  have hH' : TauCeti.IsProC 𝒞 H := (isProC_iff_tauCeti 𝒞 H).mp hH
  let s : ULift.{u} (Fin 2) → H := fun i ↦
    Fin.cases (f₁ (TauCeti.freeProC.of (ULift.up 0)))
      (fun _ ↦ f₂ (TauCeti.freeProC.of (ULift.up 0))) i.down
  obtain ⟨g, hg, huniq⟩ := TauCeti.freeProC.existsUnique_lift hH' s
  refine ⟨ofHom g,
    ⟨ofHom_freeProC_map_finOne_comp (0 : Fin 2) (hg (ULift.up 0)),
      ofHom_freeProC_map_finOne_comp (1 : Fin 2) (hg (ULift.up 1))⟩,
    fun ψ ⟨hψ₁, hψ₂⟩ ↦ hom_ext (huniq ψ.hom ?_)⟩
  rintro ⟨i⟩
  fin_cases i
  · exact freeProC_eval_of_finOne_comp (0 : Fin 2) hψ₁
  · exact freeProC_eval_of_finOne_comp (1 : Fin 2) hψ₂

/-- Negative nontrivial witness for `IsBinaryFreeProCProduct`: `ℤ/2ℤ` with `(𝟙, 𝟙)` is not the
binary free pro-`2` product of `ℤ/2ℤ` with itself, since no morphism can restrict to `(𝟙, 1)`. -/
theorem not_isBinaryFreeProCProduct_zmodTwo_diag :
    ¬ IsBinaryFreeProCProduct (fun G : FiniteGrp.{0} ↦ IsPGroup 2 G)
      (zmodProfiniteGrp 2) (zmodProfiniteGrp 2) (zmodProfiniteGrp 2)
      (𝟙 (zmodProfiniteGrp 2)) (𝟙 (zmodProfiniteGrp 2)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hbin
  have h2pro := (isProC_zmodProfiniteGrp_isPGroup 2).2
  obtain ⟨φ, ⟨h1, h2⟩, _⟩ :=
    hbin.2 h2pro (𝟙 (zmodProfiniteGrp 2)) (trivialHom (zmodProfiniteGrp 2) (zmodProfiniteGrp 2))
  have heq : 𝟙 (zmodProfiniteGrp 2) = trivialHom (zmodProfiniteGrp 2) (zmodProfiniteGrp 2) := by
    rw [← Category.id_comp φ, h1] at h2
    exact h2
  let g2 : zmodProfiniteGrp 2 := Multiplicative.ofAdd (1 : ZMod 2)
  have h10 : g2 = 1 := congrArg (fun m : zmodProfiniteGrp 2 ⟶ zmodProfiniteGrp 2 ↦ m g2) heq
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (Multiplicative.toAdd (α := ZMod 2)) h10)

/-- Positive witness for `IsFreeProCProductOfFamily`: for any `r : ℕ`, the free pro-`C` group of
rank `r` is the free pro-`C` product of `r` copies of the free pro-`C` group of rank `1`. -/
theorem isFreeProCProductOfFamily_freeProC (𝒞 : TauCeti.FiniteGroupClass.{u}) (r : ℕ) :
    IsFreeProCProductOfFamily (fun G : FiniteGrp.{u} ↦ 𝒞.mem G)
      (fun _ : Fin r ↦ of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin 1))))
      (of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin r)))) := by
  let F1 := of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin 1)))
  let Fr := of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin r)))
  let j : Fin r → (F1 ⟶ Fr) := fun k ↦
    ofHom (TauCeti.freeProC.map (C := 𝒞) fun _ : ULift.{u} (Fin 1) ↦ ULift.up k)
  refine ⟨(isProC_iff_tauCeti 𝒞 Fr).mpr (TauCeti.isProC_freeProC 𝒞 _), j, fun H hH f ↦ ?_⟩
  have hH' : TauCeti.IsProC 𝒞 H := (isProC_iff_tauCeti 𝒞 H).mp hH
  obtain ⟨g, hg, huniq⟩ := TauCeti.freeProC.existsUnique_lift hH'
    (fun x : ULift.{u} (Fin r) ↦ f x.down (TauCeti.freeProC.of (ULift.up 0)))
  refine ⟨ofHom g, fun k ↦ ofHom_freeProC_map_finOne_comp k (hg (ULift.up k)),
    fun ψ hψ ↦ hom_ext (huniq ψ.hom fun ⟨k⟩ ↦ freeProC_eval_of_finOne_comp k (hψ k))⟩

/-- Negative nontrivial witness for `IsFreeProCProductOfFamily`: `ℤ/2ℤ` is not the free pro-`2`
product of two copies of `ℤ/2ℤ`, because the product of two copies admits a surjection onto
`ℤ/2ℤ × ℤ/2ℤ` (order `4`). -/
theorem not_isFreeProCProductOfFamily_zmodTwo :
    ¬ IsFreeProCProductOfFamily (fun G : FiniteGrp.{0} ↦ IsPGroup 2 G)
      (fun _ : Fin 2 ↦ zmodProfiniteGrp 2) (zmodProfiniteGrp 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨_, j, huniv⟩
  have h2pro := (isProC_zmodProfiniteGrp_isPGroup 2).2
  let P2 := of (zmodProfiniteGrp 2 × zmodProfiniteGrp 2)
  have hprod : IsProC (fun G : FiniteGrp.{0} ↦ IsPGroup 2 G) P2 :=
    isProC_prod (isExtensionClosedVariety_isPGroup 2) h2pro h2pro
  let inlH : zmodProfiniteGrp 2 ⟶ P2 :=
    ofHom (X := zmodProfiniteGrp 2) (Y := P2)
      ⟨MonoidHom.inl (zmodProfiniteGrp 2) (zmodProfiniteGrp 2), continuous_of_discreteTopology⟩
  let inrH : zmodProfiniteGrp 2 ⟶ P2 :=
    ofHom (X := zmodProfiniteGrp 2) (Y := P2)
      ⟨MonoidHom.inr (zmodProfiniteGrp 2) (zmodProfiniteGrp 2), continuous_of_discreteTopology⟩
  obtain ⟨φ, hφ, _⟩ := huniv hprod (fun i ↦ Fin.cases inlH (fun _ ↦ inrH) i)
  let g2 : zmodProfiniteGrp 2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hg2 : g2 ≠ 1 := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (congrArg (Multiplicative.toAdd (α := ZMod 2)) h)
  have h0 : φ (j 0 g2) = (g2, 1) := congrArg (fun m : zmodProfiniteGrp 2 ⟶ P2 ↦ m g2) (hφ 0)
  have h1 : φ (j 1 g2) = (1, g2) := congrArg (fun m : zmodProfiniteGrp 2 ⟶ P2 ↦ m g2) (hφ 1)
  have hmemZ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hmem : ∀ x : zmodProfiniteGrp 2, x = 1 ∨ x = g2 := fun x ↦ by
    rcases hmemZ (Multiplicative.toAdd (x : Multiplicative (ZMod 2))) with h | h
    · exact Or.inl ((Multiplicative.toAdd (α := ZMod 2)).injective h)
    · exact Or.inr ((Multiplicative.toAdd (α := ZMod 2)).injective h)
  rcases hmem (j 0 g2) with h0' | h0'
  · rw [h0', map_one] at h0
    exact hg2 (congrArg Prod.fst h0).symm
  · rcases hmem (j 1 g2) with h1' | h1'
    · rw [h1', map_one] at h1
      exact hg2 (congrArg Prod.snd h1).symm
    · rw [h0'] at h0
      rw [h1'] at h1
      exact hg2 (congrArg Prod.fst (h0.symm.trans h1))

end Witnesses

end PaperLib.ProfiniteGrp
