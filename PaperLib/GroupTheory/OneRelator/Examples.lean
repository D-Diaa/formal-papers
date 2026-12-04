module

public import PaperLib.GroupTheory.OneRelator.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Base-Case Witnesses and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)

This module provides nontrivial positive base-case witnesses, hypothesis-sharpness counterexamples,
and concrete `Subgroup.normalGenRank` computations for one-relator group theory:

1. **Positive base-case witness (`Multiplicative (ZMod n)`, $n \ge 2$)**: every finite cyclic group
   `Multiplicative (ZMod n)` is a one-relator group $\langle a \mid a^n \rangle$, and for $n \ge 2$
   it is nontrivial, has nontrivial torsion, and every nonidentity element has cyclic centralizer
   (`Group.isOneRelatorGroup_multiplicative_zmod`,
   `Group.multiplicative_zmod_oneRelator_torsion_cyclic_centralizer`).
2. **Sharpness witness 1 (`Multiplicative (ℤ × ℤ)` — torsion hypothesis is sharp)**: the free
   abelian group of rank $2$ is a nontrivial torsion-free one-relator group
   $\langle a, b \mid [a, b] \rangle$ in which every nonidentity element has centralizer isomorphic
   to $\mathbb{Z} \times \mathbb{Z}$, which is not cyclic
   (`Group.isOneRelatorGroup_multiplicative_int_prod_int`,
   `Group.multiplicative_int_prod_int_sharpness_witness`).
3. **Sharpness witness 2 (`Equiv.Perm (Fin 3)` — one-relator hypothesis is sharp)**: the symmetric
   group $S_3$ is a nontrivial finite non-cyclic group with torsion that is unconditionally not a
   one-relator group under standard Lean axioms via
   `Group.isCyclic_of_isOneRelatorGroup_of_finite`
   (`Equiv.Perm.not_isOneRelatorGroup_fin_three`).
4. **Concrete `Subgroup.normalGenRank` witnesses**: rank `0` on `⊥`, rank `1` on nontrivial
   principal normal closures in `FreeGroup Unit`, and `2 ≤ φ.ker.normalGenRank` (with
   `¬ φ.ker.HasNormalGenRankLE 1`) for an explicit surjection
   `φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)`.

## Main declarations

* `Group.isOneRelatorGroup_multiplicative_zmod`
* `Group.multiplicative_zmod_oneRelator_torsion_cyclic_centralizer`
* `Group.isOneRelatorGroup_multiplicative_int_prod_int`
* `Group.multiplicative_int_prod_int_sharpness_witness`
* `Equiv.Perm.not_isOneRelatorGroup_fin_three`
* `FreeGroup.normalGenRank_bot_unit`
* `FreeGroup.normalGenRank_normalClosure_singleton_unit_eq_one`
* `FreeGroup.exists_surjective_perm_fin_three_two_le_normalGenRank_ker`
-/

public section

open scoped commutatorElement

/-! ### 1. Positive base-case witness: `Multiplicative (ZMod n)` -/

namespace Group

/-- Every cyclic group `Multiplicative (ZMod n)` ($n \in \mathbb{N}$) is a one-relator group,
presented by $\langle a \mid a^n \rangle$. -/
theorem isOneRelatorGroup_multiplicative_zmod (n : ℕ) :
    IsOneRelatorGroup (Multiplicative (ZMod n)) := by
  rcases n with _ | n
  · let eZ : Multiplicative (ZMod 0) ≃* Multiplicative ℤ := MulEquiv.refl _
    let f : Unit → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
    let φ : FreeGroup Unit →* Multiplicative ℤ := FreeGroup.lift f
    let ψ : Multiplicative ℤ →* FreeGroup Unit :=
      { toFun := fun z ↦ (FreeGroup.of () : FreeGroup Unit) ^ z.toAdd
        map_one' := by simp
        map_mul' := fun x y ↦ by rw [toAdd_mul, zpow_add] }
    let e : FreeGroup Unit ≃* Multiplicative ℤ :=
      MonoidHom.toMulEquiv φ ψ
        (FreeGroup.ext_hom _ _ fun () ↦ by
          change ψ (FreeGroup.lift f (FreeGroup.of ())) = FreeGroup.of ()
          rw [FreeGroup.lift_apply_of]
          simp [ψ, f])
        (MonoidHom.ext fun z ↦ by
          change φ ((FreeGroup.of () : FreeGroup Unit) ^ z.toAdd) = z
          rw [map_zpow]
          change (FreeGroup.lift f (FreeGroup.of ())) ^ z.toAdd = z
          rw [FreeGroup.lift_apply_of]
          simp [f, ← ofAdd_zsmul])
    have : IsOneRelatorGroup (FreeGroup Unit) := isOneRelatorGroup_freeGroup Unit
    exact IsOneRelatorGroup.of_mulEquiv (e.trans eZ.symm)
  · let r : FreeGroup Unit := FreeGroup.of () ^ (n + 1)
    let R : Set (FreeGroup Unit) := {r}
    let f : Unit → Multiplicative (ZMod (n + 1)) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod (n + 1))
    have hf : ∀ w ∈ R, FreeGroup.lift f w = 1 := by
      rintro _ rfl
      change FreeGroup.lift f (FreeGroup.of () ^ (n + 1)) = 1
      rw [map_pow, FreeGroup.lift_apply_of]
      change Multiplicative.ofAdd ((n + 1) • (1 : ZMod (n + 1))) = Multiplicative.ofAdd 0
      simp [nsmul_eq_mul]
    let φ : PresentedGroup R →* Multiplicative (ZMod (n + 1)) := PresentedGroup.toGroup hf
    have ha_pow : (PresentedGroup.of () : PresentedGroup R) ^ (n + 1) = 1 := by
      rw [PresentedGroup.of, ← map_pow]
      exact PresentedGroup.one_of_mem rfl
    have hpow_mod (k : ℕ) :
        (PresentedGroup.of () : PresentedGroup R) ^ (k % (n + 1)) =
          (PresentedGroup.of () : PresentedGroup R) ^ k := by
      conv_rhs =>
        rw [← Nat.div_add_mod k (n + 1), pow_add, pow_mul, ha_pow, one_pow, one_mul]
    let ψ : Multiplicative (ZMod (n + 1)) →* PresentedGroup R :=
      { toFun := fun z ↦ (PresentedGroup.of () : PresentedGroup R) ^ z.toAdd.val
        map_one' := by simp
        map_mul' := fun x y ↦ by
          rw [toAdd_mul, ZMod.val_add, hpow_mod, pow_add] }
    let e : PresentedGroup R ≃* Multiplicative (ZMod (n + 1)) :=
      MonoidHom.toMulEquiv φ ψ
        (PresentedGroup.ext fun () ↦ by
          change ψ (PresentedGroup.toGroup hf (PresentedGroup.of ())) = PresentedGroup.of ()
          rw [PresentedGroup.toGroup.of]
          change (PresentedGroup.of () : PresentedGroup R) ^ (1 : ZMod (n + 1)).val =
            PresentedGroup.of ()
          rcases n with _ | m
          · have h1 : (1 : ZMod 1).val = 0 := rfl
            have hpow1 : (PresentedGroup.of () : PresentedGroup R) ^ 1 = 1 := ha_pow
            rw [h1, pow_zero]
            exact (pow_one _).symm.trans hpow1 |>.symm
          · have : Fact (1 < m + 2) := ⟨by omega⟩
            have h1 : (1 : ZMod (m + 2)).val = 1 := ZMod.val_one (m + 2)
            rw [h1, pow_one])
        (MonoidHom.ext fun z ↦ by
          change φ ((PresentedGroup.of () : PresentedGroup R) ^ z.toAdd.val) = z
          rw [map_pow]
          change (PresentedGroup.toGroup hf (PresentedGroup.of ())) ^ z.toAdd.val = z
          rw [PresentedGroup.toGroup.of]
          change Multiplicative.ofAdd (z.toAdd.val • (1 : ZMod (n + 1))) = z
          simp [nsmul_eq_mul])
    exact IsOneRelatorGroup.of_mulEquiv_presentedGroup_small e.symm

/-- **Base-case (under standard Lean axioms) witness for Newman's centralizer theorem**: for every
  $n
\ge 2$,
`Multiplicative (ZMod n)` is a nontrivial one-relator group with nontrivial torsion in which every
nonidentity element has cyclic centralizer. -/
theorem multiplicative_zmod_oneRelator_torsion_cyclic_centralizer {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (Multiplicative (ZMod n)) ∧
      IsOneRelatorGroup (Multiplicative (ZMod n)) ∧
      (∃ g : Multiplicative (ZMod n), g ≠ 1 ∧ IsOfFinOrder g) ∧
      ∀ x : Multiplicative (ZMod n), x ≠ 1 →
        IsCyclic (Subgroup.centralizer ({x} : Set (Multiplicative (ZMod n)))) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one n] at hval
    exact Nat.one_ne_zero hval
  have hnt : Nontrivial (Multiplicative (ZMod n)) :=
    ⟨⟨Multiplicative.ofAdd 1, 1, fun h ↦ h1ne0 (Multiplicative.ofAdd.injective h)⟩⟩
  have hfin : Finite (Multiplicative (ZMod n)) :=
    Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  have htors : ∃ g : Multiplicative (ZMod n), g ≠ 1 ∧ IsOfFinOrder g :=
    ⟨Multiplicative.ofAdd 1, fun h ↦ h1ne0 (Multiplicative.ofAdd.injective h),
      isOfFinOrder_of_finite _⟩
  have hcycG : IsCyclic (Multiplicative (ZMod n)) := by
    refine ⟨⟨Multiplicative.ofAdd 1, fun x ↦ ?_⟩⟩
    refine ⟨(x.toAdd.val : ℤ), ?_⟩
    change (Multiplicative.ofAdd (1 : ZMod n)) ^ (x.toAdd.val : ℤ) = x
    rw [zpow_natCast]
    change Multiplicative.ofAdd (x.toAdd.val • (1 : ZMod n)) = x
    simp [nsmul_eq_mul]
  refine ⟨hnt, isOneRelatorGroup_multiplicative_zmod n, htors, fun x _ ↦ ?_⟩
  exact isCyclic_of_injective (Subgroup.centralizer ({x} : Set (Multiplicative (ZMod n)))).subtype
    Subtype.val_injective

/-! ### 2. Sharpness witness 1: `Multiplicative (ℤ × ℤ)` (dropping torsion) -/

/-- The free abelian group `Multiplicative (ℤ × ℤ)` is a one-relator group, presented by
$\langle a, b \mid [a, b] \rangle$. -/
theorem isOneRelatorGroup_multiplicative_int_prod_int :
    IsOneRelatorGroup (Multiplicative (ℤ × ℤ)) := by
  let r : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  let R : Set (FreeGroup (Fin 2)) := {r}
  let f : Fin 2 → Multiplicative (ℤ × ℤ) :=
    ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  have hf : ∀ w ∈ R, FreeGroup.lift f w = 1 := by
    rintro _ rfl
    simp only [r, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  let φ : PresentedGroup R →* Multiplicative (ℤ × ℤ) := PresentedGroup.toGroup hf
  have hcomm : Commute (PresentedGroup.of (0 : Fin 2) : PresentedGroup R)
      (PresentedGroup.of (1 : Fin 2)) := by
    rw [← commutatorElement_eq_one_iff_commute, PresentedGroup.of, PresentedGroup.of,
      ← map_commutatorElement]
    exact PresentedGroup.one_of_mem rfl
  let ψ : Multiplicative (ℤ × ℤ) →* PresentedGroup R :=
    { toFun := fun p ↦ (PresentedGroup.of 0 ^ p.toAdd.1) * (PresentedGroup.of 1 ^ p.toAdd.2)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_assoc,
          ← mul_assoc (PresentedGroup.of 0 ^ q.toAdd.1),
          (hcomm.zpow_zpow q.toAdd.1 p.toAdd.2).eq, mul_assoc, mul_assoc] }
  let e : PresentedGroup R ≃* Multiplicative (ℤ × ℤ) :=
    MonoidHom.toMulEquiv φ ψ
      (PresentedGroup.ext <| Fin.forall_fin_two.mpr
        ⟨by
          change ψ (PresentedGroup.toGroup hf (PresentedGroup.of 0)) = PresentedGroup.of 0
          rw [PresentedGroup.toGroup.of]
          simp [ψ, f],
        by
          change ψ (PresentedGroup.toGroup hf (PresentedGroup.of 1)) = PresentedGroup.of 1
          rw [PresentedGroup.toGroup.of]
          simp [ψ, f]⟩)
      (MonoidHom.ext fun p ↦ by
        let ab := Multiplicative.toAdd p
        change φ ((PresentedGroup.of 0 ^ ab.1) * (PresentedGroup.of 1 ^ ab.2)) = p
        have h0 : φ (PresentedGroup.of 0) = Multiplicative.ofAdd (1, 0) :=
          PresentedGroup.toGroup.of hf
        have h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd (0, 1) :=
          PresentedGroup.toGroup.of hf
        rw [map_mul, map_zpow, map_zpow, h0, h1, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
        have hab : ab.1 • ((1 : ℤ), (0 : ℤ)) + ab.2 • ((0 : ℤ), (1 : ℤ)) = ab := by
          ext <;> simp
        rw [hab, ofAdd_toAdd])
  exact IsOneRelatorGroup.of_mulEquiv_presentedGroup_small e.symm

/-- **Sharpness (under standard Lean axioms) witness (dropping torsion in Newman's centralizer
theorem)**:
`Multiplicative (ℤ × ℤ)` is a nontrivial torsion-free one-relator group containing a nonidentity
element whose centralizer is not cyclic. -/
theorem multiplicative_int_prod_int_sharpness_witness :
    Nontrivial (Multiplicative (ℤ × ℤ)) ∧
      IsOneRelatorGroup (Multiplicative (ℤ × ℤ)) ∧
      (∀ g : Multiplicative (ℤ × ℤ), g ≠ 1 → ¬ IsOfFinOrder g) ∧
      ∃ x : Multiplicative (ℤ × ℤ),
        x ≠ 1 ∧ ¬ IsCyclic (Subgroup.centralizer ({x} : Set (Multiplicative (ℤ × ℤ)))) := by
  have hnt : Nontrivial (Multiplicative (ℤ × ℤ)) :=
    ⟨⟨Multiplicative.ofAdd (1, 0), 1, by decide⟩⟩
  have htf : ∀ g : Multiplicative (ℤ × ℤ), g ≠ 1 → ¬ IsOfFinOrder g := by
    intro g hg hfin
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    obtain ⟨n, hn_pos, hpow⟩ := hfin
    have hadd : n • g.toAdd = 0 := by
      have h1 : Multiplicative.toAdd (g ^ n) = Multiplicative.toAdd (1 : Multiplicative (ℤ × ℤ)) :=
        congrArg Multiplicative.toAdd hpow
      simpa using h1
    have h1 : (n : ℤ) * g.toAdd.1 = 0 := by simpa using congrArg Prod.fst hadd
    have h2 : (n : ℤ) * g.toAdd.2 = 0 := by simpa using congrArg Prod.snd hadd
    have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn_pos.ne'
    have hg0 : g.toAdd = (0, 0) := Prod.ext ((mul_eq_zero.mp h1).resolve_left hn0)
      ((mul_eq_zero.mp h2).resolve_left hn0)
    exact hg (Multiplicative.toAdd.injective hg0)
  have hnot_cyc : ¬ IsCyclic (Multiplicative (ℤ × ℤ)) := by
    rintro ⟨⟨g, hg⟩⟩
    obtain ⟨k, hk⟩ := hg (Multiplicative.ofAdd (1, 0))
    obtain ⟨l, hl⟩ := hg (Multiplicative.ofAdd (0, 1))
    have hk' : k • g.toAdd = (1, 0) := by
      have h1 : Multiplicative.toAdd (g ^ k) = Multiplicative.toAdd (Multiplicative.ofAdd (1, 0)) :=
        congrArg Multiplicative.toAdd hk
      simpa using h1
    have hl' : l • g.toAdd = (0, 1) := by
      have h1 : Multiplicative.toAdd (g ^ l) = Multiplicative.toAdd (Multiplicative.ofAdd (0, 1)) :=
        congrArg Multiplicative.toAdd hl
      simpa using h1
    have hk1 : k * g.toAdd.1 = 1 := by simpa using congrArg Prod.fst hk'
    have hk2 : k * g.toAdd.2 = 0 := by simpa using congrArg Prod.snd hk'
    have hl2 : l * g.toAdd.2 = 1 := by simpa using congrArg Prod.snd hl'
    have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk1
    have hg2 : g.toAdd.2 = 0 := (mul_eq_zero.mp hk2).resolve_left hk0
    simp [hg2] at hl2
  refine ⟨hnt, isOneRelatorGroup_multiplicative_int_prod_int, htf,
    Multiplicative.ofAdd (1, 0), by decide, fun hcyc ↦ hnot_cyc ?_⟩
  have htop : Subgroup.centralizer ({Multiplicative.ofAdd (1, 0)} : Set (Multiplicative (ℤ × ℤ))) =
      ⊤ := by
    ext y
    simp [Subgroup.mem_centralizer_iff, mul_comm]
  let e : Subgroup.centralizer ({Multiplicative.ofAdd (1, 0)} : Set (Multiplicative (ℤ × ℤ))) ≃*
      Multiplicative (ℤ × ℤ) :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

end Group

/-! ### 3. Sharpness witness 2: `Equiv.Perm (Fin 3)` (not a one-relator group in Lean with standard
axioms) -/

namespace Equiv.Perm

/-- **Sharpness (under standard Lean axioms) witness (dropping `IsOneRelatorGroup`)**: the symmetric
group
`Equiv.Perm (Fin 3)` is a nontrivial finite non-cyclic group with torsion and is unconditionally
not a one-relator group. -/
theorem not_isOneRelatorGroup_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Finite (Equiv.Perm (Fin 3)) ∧
      (∃ g : Equiv.Perm (Fin 3), g ≠ 1 ∧ IsOfFinOrder g) ∧
      ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
      ¬ Group.IsOneRelatorGroup (Equiv.Perm (Fin 3)) := by
  have hswap_ne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨Equiv.swap 0 1, 1, hswap_ne⟩⟩
  have htors : ∃ g : Equiv.Perm (Fin 3), g ≠ 1 ∧ IsOfFinOrder g :=
    ⟨Equiv.swap 0 1, hswap_ne, isOfFinOrder_of_finite _⟩
  have hnot_cyc : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
    intro hcyc
    have hcomm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap 0 1 :=
      (IsCyclic.commGroup (α := Equiv.Perm (Fin 3))).mul_comm _ _
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1) hcomm
  exact ⟨hnt, inferInstance, htors, hnot_cyc,
    Group.not_isOneRelatorGroup_of_finite_of_not_isCyclic hnot_cyc⟩

end Equiv.Perm

/-! ### 4. Concrete `Subgroup.normalGenRank` witnesses -/

namespace FreeGroup

/-- Concrete `Subgroup.normalGenRank` witness of rank `0`: the trivial normal subgroup of
`FreeGroup Unit` has normal generator rank `0`. -/
theorem normalGenRank_bot_unit :
    (⊥ : Subgroup (FreeGroup Unit)).normalGenRank = 0 :=
  Subgroup.normalGenRank_bot

/-- Concrete `Subgroup.normalGenRank` witness of rank `1`: the normal closure of any nonidentity
word `r : FreeGroup Unit` (in particular `FreeGroup.of () ^ 2`) has normal generator rank `1`. -/
theorem normalGenRank_normalClosure_singleton_unit_eq_one {r : FreeGroup Unit} (hr : r ≠ 1) :
    (Subgroup.normalClosure ({r} : Set (FreeGroup Unit))).normalGenRank = 1 := by
  have hle : (Subgroup.normalClosure ({r} : Set (FreeGroup Unit))).normalGenRank ≤ 1 :=
    Subgroup.normalGenRank_normalClosure_singleton_le_one r
  have hne0 : (Subgroup.normalClosure ({r} : Set (FreeGroup Unit))).normalGenRank ≠ 0 := by
    intro h0
    have hbot : Subgroup.normalClosure ({r} : Set (FreeGroup Unit)) = ⊥ :=
      Subgroup.normalGenRank_eq_zero_iff.mp h0
    have hmem : r ∈ (⊥ : Subgroup (FreeGroup Unit)) :=
      hbot ▸ Subgroup.subset_normalClosure rfl
    exact hr hmem
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle)
  rw [← hn] at hle hne0 ⊢
  have hn_le : n ≤ 1 := Nat.cast_le.mp hle
  have hn_ne : n ≠ 0 := fun h ↦ hne0 (by simp [h])
  have hn1 : n = 1 := by omega
  simp [hn1]

/-- Concrete `Subgroup.normalGenRank` witness of rank `≥ 2`: there exists a surjective homomorphism
`φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)` whose kernel has `2 ≤ φ.ker.normalGenRank` and
`¬ φ.ker.HasNormalGenRankLE 1`. -/
theorem exists_surjective_perm_fin_three_two_le_normalGenRank_ker :
    ∃ φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3),
      Function.Surjective φ ∧
        2 ≤ φ.ker.normalGenRank ∧
        ¬ φ.ker.HasNormalGenRankLE 1 := by
  let f : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) := FreeGroup.lift f
  have h0 : φ (FreeGroup.of 0) = Equiv.swap 0 1 := FreeGroup.lift_apply_of
  have h1 : φ (FreeGroup.of 1) = Equiv.swap 1 2 := FreeGroup.lift_apply_of
  have hsurj : Function.Surjective φ := by
    intro σ
    have hmem : σ ∈ φ.range := by
      have h01 : Equiv.swap (0 : Fin 3) 1 ∈ φ.range := ⟨FreeGroup.of 0, h0⟩
      have h12 : Equiv.swap (1 : Fin 3) 2 ∈ φ.range := ⟨FreeGroup.of 1, h1⟩
      have h02 : Equiv.swap (0 : Fin 3) 2 ∈ φ.range := by
        have heq : Equiv.swap (0 : Fin 3) 2 =
            Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
        rw [heq]
        exact mul_mem (mul_mem h01 h12) h01
      have h012 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ φ.range := mul_mem h01 h12
      have h021 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ∈ φ.range := mul_mem h12 h01
      have hall : ∀ τ : Equiv.Perm (Fin 3),
          τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 ∨
            τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
        decide
      rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact h01
      · exact h12
      · exact h02
      · exact h012
      · exact h021
    exact hmem
  let e : (FreeGroup (Fin 2) ⧸ φ.ker) ≃* Equiv.Perm (Fin 3) :=
    QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have hnot_one : ¬ Group.IsOneRelatorGroup (FreeGroup (Fin 2) ⧸ φ.ker) := fun h ↦
    Equiv.Perm.not_isOneRelatorGroup_fin_three.2.2.2.2
      ((Group.isOneRelatorGroup_congr e).mp h)
  exact ⟨φ, hsurj, two_le_normalGenRank_of_not_isOneRelatorGroup φ.ker hnot_one,
    not_hasNormalGenRankLE_one_of_not_isOneRelatorGroup φ.ker hnot_one⟩

end FreeGroup

end
