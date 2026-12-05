module

public import PaperLib.RepresentationTheory.VirasoroModule.DixmierSchur
public import PaperLib.RepresentationTheory.VirasoroModule.PositiveInduction

/-!
# Virasoro Verma Modules and Simple Highest-Weight Modules

This file constructs the Virasoro Verma module `VermaModule K h c` ($M(h, c)$) of conformal weight
$h \in K$ and central charge $c \in K$ by inducing the one-dimensional `nonnegSubalgebra K`-module
`HighestWeightChar K h` ($\mathtt{l}_0 \mapsto h$, $\mathtt{l}_i \mapsto 0$ for $i \ge 1$), proves
via distinct $\mathtt{l}_0$-weight homogeneity that `VermaModule K h c` has a unique maximal proper
submodule `vermaMaxSubmodule K h c`, and defines the simple highest-weight module
`SimpleHighestWeightModule K h c` ($L(h, c)$).

We also record the sharpness non-irreducibility theorem `not_isIrreducible_verma_zero_zero` and
`not_nonempty_verma_equiv_simple_zero_zero` ($M(0, 0) \not\simeq L(0, 0)$),
together with the intrinsic characterization `isSimpleHighestWeightModule_iff` of simple
highest-weight Virasoro modules.

## Main declarations

* `VirasoroAlgebra.HighestWeightChar`: 1-dimensional $\mathfrak{V}_+$-module $K_h$.
* `VirasoroAlgebra.VermaModule`: Verma module $M(h, c) = \mathrm{Ind}_c(K_h)$.
* `VirasoroAlgebra.vermaMaxSubmodule`: unique maximal proper submodule of $M(h, c)$, with
  `vermaMaxSubmodule_isCoatom`.
* `VirasoroAlgebra.SimpleHighestWeightModule`: simple quotient $L(h, c)$ of $M(h, c)$.
* `VirasoroAlgebra.not_isIrreducible_verma_zero_zero`: $M(0, 0)$ is reducible.
* `VirasoroAlgebra.IsSimpleHighestWeightModule` and `isSimpleHighestWeightModule_iff`: intrinsic
  highest-weight vector characterization of $L(h, c)$.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra (pbwMonomial pbwMonomial_nil pbwMonomial_cons
  pbwMonomial_mem_pbwFiltration pbwFiltration envelopingDerivation envelopingDerivation_mul
  envelopingDerivation_ι map map_ι representation representation_ι_apply map_representation
  asModule isScalarTower_asModule asModule_smul_def asModule_ι_smul
  smul_mem_of_forall_ι_smul_mem)

namespace VirasoroAlgebra

section ZeroCoeffHelper

/-- Every commutator in `nonnegSubalgebra K` has zero coefficient on `l_0`. -/
theorem nonneg_lie_toFinsupp_some_zero {K : Type*} [Field K] [CharZero K]
    (x y : nonnegSubalgebra K) :
    (⁅x, y⁆ : nonnegSubalgebra K).1.toFinsupp (some 0) = 0 := by
  change (⁅x.1, y.1⁆).toFinsupp (some 0) = 0
  have hx : x.1 ∈ Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i}) := by
    rw [← nonnegSubalgebra_def]; exact x.2
  have hy : y.1 ∈ Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i}) := by
    rw [← nonnegSubalgebra_def]; exact y.2
  suffices ∀ u ∈ Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i}),
      ∀ v ∈ Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i}),
      (⁅u, v⁆).toFinsupp (some 0) = 0 from this x.1 hx y.1 hy
  intro u hu v hv
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_lie, toFinsupp_add, Finsupp.add_apply, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [smul_lie, toFinsupp_smul, Finsupp.smul_apply, ha, smul_zero]) hu
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  rw [basis_some]
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [lie_add, toFinsupp_add, Finsupp.add_apply, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [lie_smul, toFinsupp_smul, Finsupp.smul_apply, ha, smul_zero]) hv
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  rw [basis_some, lie_gen_gen]
  by_cases hij : i + j = 0
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0; simp
  · simp only [hij, ↓reduceIte, add_zero, toFinsupp_smul, toFinsupp_gen, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (by intro h; injection h; omega : some 0 ≠ some (i + j)), smul_zero]

end ZeroCoeffHelper

section HighestWeightChar

/-- One-dimensional `nonnegSubalgebra K`-module on which `l_0` acts by `h` and `l_i` (`i ≥ 1`) by
`0`. -/
structure HighestWeightChar (K : Type*) (h : K) where
  /-- Underlying scalar value. -/
  val : K

namespace HighestWeightChar

@[ext] theorem ext {K : Type*} {h : K} {a b : HighestWeightChar K h} (hab : a.val = b.val) :
    a = b := by cases a; cases b; congr

section Ring
variable {K : Type*} [Field K] {h : K}

instance instAddCommGroup : AddCommGroup (HighestWeightChar K h) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul k a := ⟨k • a.val⟩
  zsmul k a := ⟨k • a.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

instance instModule : Module K (HighestWeightChar K h) where
  smul c a := ⟨c * a.val⟩
  one_smul _ := ext (one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _)
  zero_smul _ := ext (zero_mul _)

@[simp] theorem val_zero : (0 : HighestWeightChar K h).val = 0 := by rfl

@[simp] theorem val_add (a b : HighestWeightChar K h) : (a + b).val = a.val + b.val := by rfl

@[simp] theorem val_smul (c : K) (a : HighestWeightChar K h) : (c • a).val = c * a.val := by rfl

instance instNontrivial : Nontrivial (HighestWeightChar K h) :=
  ⟨⟨⟨1⟩, ⟨0⟩, fun heq ↦ one_ne_zero (congrArg val heq)⟩⟩

end Ring

/-- Canonical `K`-linear equivalence `HighestWeightChar K h ≃ₗ[K] K`. -/
def equiv (K : Type*) [Field K] (h : K) : HighestWeightChar K h ≃ₗ[K] K where
  toFun a := a.val
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply {K : Type*} [Field K] {h : K} (a : HighestWeightChar K h) :
    equiv K h a = a.val := by rfl

@[simp] theorem equiv_symm_apply {K : Type*} [Field K] {h : K} (c : K) :
    (equiv K h).symm c = ⟨c⟩ := by rfl

section Lie
variable {K : Type*} [Field K] [CharZero K] {h : K}

noncomputable instance instLieRingModule :
    LieRingModule (nonnegSubalgebra K) (HighestWeightChar K h) where
  bracket x a := ⟨(x.1.toFinsupp (some 0) * h) * a.val⟩
  add_lie _ _ _ := ext <| by simp [add_mul]
  lie_add _ _ _ := ext <| by simp [mul_add]
  leibniz_lie x y a := ext <| by
    change (x.1.toFinsupp (some 0) * h) * ((y.1.toFinsupp (some 0) * h) * a.val) =
      ((⁅x, y⁆ : nonnegSubalgebra K).1.toFinsupp (some 0) * h) * a.val +
        (y.1.toFinsupp (some 0) * h) * ((x.1.toFinsupp (some 0) * h) * a.val)
    rw [nonneg_lie_toFinsupp_some_zero]; ring

noncomputable instance instLieModule :
    LieModule K (nonnegSubalgebra K) (HighestWeightChar K h) where
  smul_lie c x a := ext <| by
    change (((c • x.1).toFinsupp (some 0) * h) * a.val) = c * ((x.1.toFinsupp (some 0) * h) * a.val)
    rw [toFinsupp_smul, Finsupp.smul_apply, smul_eq_mul]; ring
  lie_smul c x a := ext <| by
    change ((x.1.toFinsupp (some 0) * h) * (c * a.val)) = c * ((x.1.toFinsupp (some 0) * h) * a.val)
    ring

@[simp] theorem lie_nonnegGen_zero (a : HighestWeightChar K h) :
    ⁅nonnegGen K 0, a⁆ = h • a :=
  ext <| by
    change (((nonnegGen K 0).1.toFinsupp (some 0) * h) * a.val) = h * a.val
    rw [coe_nonnegGen]; simp

@[simp] theorem lie_nonnegGen_of_pos {i : ℕ} (hi : 1 ≤ i) (a : HighestWeightChar K h) :
    ⁅nonnegGen K i, a⁆ = 0 :=
  ext <| by
    change (((nonnegGen K i).1.toFinsupp (some 0) * h) * a.val) = 0
    rw [coe_nonnegGen, toFinsupp_gen,
      Finsupp.single_eq_of_ne (by intro hc; injection hc; omega), zero_mul, zero_mul]

instance instIsIrreducible :
    LieModule.IsIrreducible K (nonnegSubalgebra K) (HighestWeightChar K h) := by
  refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
  obtain ⟨w, hwP, hw_ne⟩ : ∃ w ∈ P, w ≠ 0 := by
    by_contra hall
    exact hP ((LieSubmodule.eq_bot_iff P).mpr fun z hz ↦ Classical.not_not.mp fun hne ↦
      hall ⟨z, hz, hne⟩)
  have hw_val : w.val ≠ 0 := fun h0 ↦ hw_ne (ext h0)
  have hone : (⟨1⟩ : HighestWeightChar K h) ∈ P := by
    have hsm := P.smul_mem w.val⁻¹ hwP
    rwa [show w.val⁻¹ • w = ⟨1⟩ from ext (inv_mul_cancel₀ hw_val)] at hsm
  ext v; simp only [LieSubmodule.mem_top, iff_true]
  have hv_eq : v = v.val • ⟨1⟩ := ext (mul_one v.val).symm
  rw [hv_eq]; exact P.smul_mem v.val hone

end Lie

end HighestWeightChar

end HighestWeightChar

section VermaAndSimple

variable (K : Type*) [Field K] [CharZero K]

/-- **Virasoro Verma module** `M(h, c) = Ind_c(K_h)` of conformal weight `h` and central charge
`c`. -/
abbrev VermaModule (h c : K) := InducedCentral K c (HighestWeightChar K h)

/-- Canonical highest-weight generator `v_{h,c} = 1 ⊗ 1` of `VermaModule K h c`. -/
noncomputable def vermaGen (h c : K) : VermaModule K h c :=
  includeInducedCentral K c (HighestWeightChar K h) ⟨1⟩

theorem vermaGen_def (h c : K) :
    vermaGen K h c = includeInducedCentral K c (HighestWeightChar K h) ⟨1⟩ := by rfl

/-- PBW coordinate equivalence `VermaModule K h c ≃ₗ[K] (NegModeExp →₀ K)`. -/
noncomputable def vermaPBWEquiv (h c : K) : VermaModule K h c ≃ₗ[K] (NegModeExp →₀ K) :=
  (inducedCentralPBWEquiv K c (HighestWeightChar K h)).trans
    (Finsupp.mapRange.linearEquiv (HighestWeightChar.equiv K h))

@[simp] theorem vermaPBWEquiv_vermaGen (h c : K) :
    vermaPBWEquiv K h c (vermaGen K h c) = Finsupp.single 0 1 := by
  simp [vermaPBWEquiv, vermaGen_def]

theorem vermaGen_ne_zero (h c : K) : vermaGen K h c ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun z ↦ vermaPBWEquiv K h c z 0) h0
  simp at h1

@[simp] theorem lie_gen_zero_vermaGen (h c : K) :
    ⁅gen K 0, vermaGen K h c⁆ = h • vermaGen K h c := by
  rw [vermaGen_def, ← Nat.cast_zero, ← coe_nonnegGen K 0, lie_nonneg_includeInducedCentral,
    HighestWeightChar.lie_nonnegGen_zero, map_smul]

@[simp] theorem lie_pos_vermaGen (h c : K) {i : ℕ} (hi : 1 ≤ i) :
    ⁅gen K (i : ℤ), vermaGen K h c⁆ = 0 := by
  rw [vermaGen_def, ← coe_nonnegGen K i, lie_nonneg_includeInducedCentral,
    HighestWeightChar.lie_nonnegGen_of_pos hi, map_zero]

variable {K}

private noncomputable def vermaBasis (h c : K)
    (i : NegModeExp) : VermaModule K h c :=
  (vermaPBWEquiv K h c).symm (Finsupp.single i 1)

private lemma vermaBasis_zero (h c : K) :
    vermaBasis h c 0 = vermaGen K h c := by
  apply (vermaPBWEquiv K h c).injective
  simp [vermaBasis]

private lemma lie_gen_zero_vermaBasis (h c : K)
    (i : NegModeExp) :
    ⁅gen K 0, vermaBasis h c i⁆ = (h - (NegModeExp.wt i : K)) • vermaBasis h c i := by
  have hvb : vermaBasis h c i = actNegWord c (sortedWord i) (⟨1⟩ : HighestWeightChar K h) := by
    rw [actNegWord_sortedWord]
    apply (inducedCentralPBWEquiv K c (HighestWeightChar K h)).injective
    simp [vermaBasis, vermaPBWEquiv]
  rw [hvb, lie_zero_actNegWord, wordWt_sortedWord, HighestWeightChar.lie_nonnegGen_zero,
    actNegWord_sortedWord, actNegWord_sortedWord, ← Finsupp.smul_single, map_smul,
    sub_smul, sub_eq_add_neg, add_comm]

private lemma vermaGen_mem_of_mem_lieSubmodule {h c : K}
    {P : LieSubmodule K (VirasoroAlgebra K) (VermaModule K h c)} {z : VermaModule K h c}
    (hz : z ∈ P) (hc0 : vermaPBWEquiv K h c z 0 ≠ 0) : vermaGen K h c ∈ P := by
  let fz := vermaPBWEquiv K h c z
  let part (w : ℕ) : VermaModule K h c :=
    ∑ i ∈ fz.support with NegModeExp.wt i = w, fz i • vermaBasis h c i
  have hpart0 : part 0 = fz 0 • vermaGen K h c := by
    dsimp [part]
    rw [Finset.sum_eq_single 0]
    · rw [vermaBasis_zero]
    · intro i hi hi0; exfalso; exact hi0 (NegModeExp.wt_eq_zero_iff.mp (Finset.mem_filter.mp hi).2)
    · intro h0_not
      have h0 : 0 ∈ fz.support := Finsupp.mem_support_iff.mpr hc0
      exact absurd (Finset.mem_filter.mpr ⟨h0, NegModeExp.wt_zero⟩) h0_not
  have hlie_part : ∀ w : ℕ, ⁅gen K 0, part w⁆ = (h - (w : K)) • part w := fun w ↦ by
    dsimp [part]; rw [lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lie_smul, lie_gen_zero_vermaBasis, (Finset.mem_filter.mp hi).2, smul_comm]
  let S : Finset ℕ := (fz.support.image NegModeExp.wt).erase 0
  have hz_eq : z = part 0 + ∑ w ∈ S, part w := by
    have hz_all : z = ∑ i ∈ fz.support, fz i • vermaBasis h c i := by
      apply (vermaPBWEquiv K h c).injective
      rw [map_sum]
      simp only [vermaBasis, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_single,
        smul_eq_mul,
        mul_one]
      exact (Finsupp.sum_single fz).symm
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := fz.support)
      (t := insert 0 S) (g := NegModeExp.wt)
      (fun i hi ↦ by
        by_cases hw0 : NegModeExp.wt i = 0
        · exact Finset.mem_insert.mpr (Or.inl hw0)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
            ⟨hw0, Finset.mem_image_of_mem _ hi⟩)))
      (fun i ↦ fz i • vermaBasis h c i)).symm
    rw [Finset.sum_insert (Finset.notMem_erase 0 _)] at hfib
    exact hz_all.trans hfib
  have hproj : ∀ (T : Finset ℕ), 0 ∉ T → ∀ (coeff : ℕ → K),
      part 0 + ∑ w ∈ T, coeff w • part w ∈ P → part 0 ∈ P := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert w₀ T hw₀_not ih =>
      intro h0_not coeff hmem
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ h0_not (h0 ▸ Finset.mem_insert_self _ _)
      have hT0 : 0 ∉ T := fun h0 ↦ h0_not (Finset.mem_insert_of_mem h0)
      let y := ⁅gen K 0, part 0 + ∑ w ∈ insert w₀ T, coeff w • part w⁆ -
        (h - (w₀ : K)) • (part 0 + ∑ w ∈ insert w₀ T, coeff w • part w)
      have hyP : y ∈ P := P.sub_mem (P.lie_mem hmem) (P.smul_mem _ hmem)
      have hy_eq : y = (w₀ : K) • (part 0 +
          ∑ w ∈ T, ((w₀ : K)⁻¹ * ((w₀ : K) - (w : K)) * coeff w) • part w) := by
        dsimp only [y]
        rw [Finset.sum_insert hw₀_not, lie_add, lie_add, lie_smul, hlie_part 0,
          hlie_part w₀, lie_sum, Nat.cast_zero, sub_zero, smul_add, smul_add]
        have hsum_eq : ∑ x ∈ T, ⁅gen K 0, coeff x • part x⁆ -
            (h - (w₀ : K)) • ∑ x ∈ T, coeff x • part x =
            (w₀ : K) • ∑ x ∈ T, ((w₀ : K)⁻¹ * ((w₀ : K) - (x : K)) * coeff x) • part x := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [lie_smul, hlie_part x, smul_smul, smul_smul, ← sub_smul, smul_smul]
          congr 1
          have hw₀_k : (w₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr hw₀_ne
          field_simp [hw₀_k]; ring
        have hmain : h • part 0 + (coeff w₀ • (h - (w₀ : K)) • part w₀ +
              ∑ x ∈ T, ⁅gen K 0, coeff x • part x⁆) -
            ((h - (w₀ : K)) • part 0 + ((h - (w₀ : K)) • coeff w₀ • part w₀ +
              (h - (w₀ : K)) • ∑ x ∈ T, coeff x • part x)) =
            (h • part 0 - (h - (w₀ : K)) • part 0) +
              (coeff w₀ • (h - (w₀ : K)) • part w₀ - (h - (w₀ : K)) • coeff w₀ • part w₀) +
              (∑ x ∈ T, ⁅gen K 0, coeff x • part x⁆ -
                (h - (w₀ : K)) • ∑ x ∈ T, coeff x • part x) := by abel
        rw [hmain, smul_comm (coeff w₀), sub_self, add_zero, ← sub_smul, show h - (h - (w₀ : K)) =
          (w₀ : K) by ring, hsum_eq, ← smul_add]
      have hsc : (w₀ : K)⁻¹ • y ∈ P := P.smul_mem _ hyP
      have hw₀_k : (w₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr hw₀_ne
      rw [hy_eq, inv_smul_smul₀ hw₀_k] at hsc
      exact ih hT0 _ hsc
  have hp0 : part 0 ∈ P := hproj S (Finset.notMem_erase 0 _) (fun _ ↦ 1) (by
    simpa only [one_smul] using (hz_eq ▸ hz))
  rw [hpart0] at hp0
  have hsm := P.smul_mem (fz 0)⁻¹ hp0
  rwa [inv_smul_smul₀ hc0] at hsm

private lemma verma_eq_top_of_vermaGen_mem {h c : K}
    {P : LieSubmodule K (VirasoroAlgebra K) (VermaModule K h c)}
    (hgen : vermaGen K h c ∈ P) : P = ⊤ := by
  let _ : Module (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) (VermaModule K h c) :=
    asModule K (VirasoroAlgebra K) (VermaModule K h c)
  have _ : IsScalarTower K (UniversalEnvelopingAlgebra K (VirasoroAlgebra K))
      (VermaModule K h c) := isScalarTower_asModule K (VirasoroAlgebra K) (VermaModule K h c)
  have hrep : ∀ (u : UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) (r : K),
      representation K (VirasoroAlgebra K) (VermaModule K h c) u
        (includeInducedCentral K c (HighestWeightChar K h) ⟨r⟩) ∈ P := fun u r ↦ by
    have hr : includeInducedCentral K c (HighestWeightChar K h) ⟨r⟩ ∈ P := by
      have heq : (⟨r⟩ : HighestWeightChar K h) = r • ⟨1⟩ :=
        HighestWeightChar.ext (mul_one r).symm
      rw [heq, map_smul, ← vermaGen_def]; exact P.smul_mem r hgen
    rw [← asModule_smul_def]
    exact smul_mem_of_forall_ι_smul_mem (P := P.toSubmodule)
      (fun x m hm ↦ by rw [asModule_ι_smul]; exact P.lie_mem hm) u _ hr
  ext z; simp only [LieSubmodule.mem_top, iff_true]
  let fz := inducedCentralPBWEquiv K c (HighestWeightChar K h) z
  have hz_eq : z = ∑ i ∈ fz.support,
      (inducedCentralPBWEquiv K c (HighestWeightChar K h)).symm (Finsupp.single i (fz i)) := by
    apply (inducedCentralPBWEquiv K c (HighestWeightChar K h)).injective
    rw [map_sum]; simp only [LinearEquiv.apply_symm_apply]
    exact (Finsupp.sum_single fz).symm
  rw [hz_eq]
  refine P.toSubmodule.sum_mem fun i _ ↦ ?_
  rw [inducedCentralPBWEquiv_symm_single]
  exact hrep _ (fz i).val

variable (K)

/-- **Unique maximal submodule of `VermaModule K h c`**: the sum of all proper submodules of
`VermaModule K h c`, equivalently all submodules missing `vermaGen K h c`. -/
noncomputable def vermaMaxSubmodule (h c : K) :
    LieSubmodule K (VirasoroAlgebra K) (VermaModule K h c) where
  carrier := {z | ∃ P : LieSubmodule K (VirasoroAlgebra K) (VermaModule K h c),
    vermaGen K h c ∉ P ∧ z ∈ P}
  zero_mem' := ⟨⊥, fun h0 ↦ vermaGen_ne_zero K h c (by rwa [LieSubmodule.mem_bot] at h0),
    (⊥ : LieSubmodule _ _ _).zero_mem⟩
  add_mem' {a b} := by
    rintro ⟨P₁, hP₁, ha⟩ ⟨P₂, hP₂, hb⟩
    refine ⟨P₁ ⊔ P₂, fun hgen ↦ ?_, Submodule.add_mem_sup ha hb⟩
    have hker : ∀ z ∈ (P₁.toSubmodule ⊔ P₂.toSubmodule), vermaPBWEquiv K h c z 0 = 0 := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      have hx0 : vermaPBWEquiv K h c x 0 = 0 :=
        Classical.not_not.mp fun hne ↦ hP₁ (vermaGen_mem_of_mem_lieSubmodule hx hne)
      have hy0 : vermaPBWEquiv K h c y 0 = 0 :=
        Classical.not_not.mp fun hne ↦ hP₂ (vermaGen_mem_of_mem_lieSubmodule hy hne)
      rw [map_add, Finsupp.add_apply, hx0, hy0, add_zero]
    have hgen' : vermaGen K h c ∈ P₁.toSubmodule ⊔ P₂.toSubmodule := by
      rw [← LieSubmodule.sup_toSubmodule]; exact hgen
    have h1 := hker (vermaGen K h c) hgen'
    rw [vermaPBWEquiv_vermaGen, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  smul_mem' r {a} := by rintro ⟨P, hP, ha⟩; exact ⟨P, hP, P.smul_mem r ha⟩
  lie_mem {x a} := by rintro ⟨P, hP, ha⟩; exact ⟨P, hP, P.lie_mem ha⟩

theorem vermaGen_notMem_vermaMaxSubmodule (h c : K) :
    vermaGen K h c ∉ vermaMaxSubmodule K h c := by
  rintro ⟨P, hP, hmem⟩; exact hP hmem

/-- `vermaMaxSubmodule K h c` is the unique maximal `VirasoroAlgebra K`-submodule of
`VermaModule K h c`. -/
theorem vermaMaxSubmodule_isCoatom (h c : K) : IsCoatom (vermaMaxSubmodule K h c) := by
  refine ⟨fun htop ↦ vermaGen_notMem_vermaMaxSubmodule K h c (htop ▸ trivial), fun Q hlt ↦ ?_⟩
  by_contra hQ_ne_top
  have hnot : vermaGen K h c ∉ Q := fun hgen ↦ hQ_ne_top (verma_eq_top_of_vermaGen_mem hgen)
  have hle : Q ≤ vermaMaxSubmodule K h c := fun z hz ↦ ⟨Q, hnot, hz⟩
  exact not_le_of_gt hlt hle

theorem le_vermaMaxSubmodule_of_ne_top {h c : K}
    {P : LieSubmodule K (VirasoroAlgebra K) (VermaModule K h c)} (hP : P ≠ ⊤) :
    P ≤ vermaMaxSubmodule K h c :=
  fun _ hz ↦ ⟨P, fun hgen ↦ hP (verma_eq_top_of_vermaGen_mem hgen), hz⟩

/-- **Simple highest-weight Virasoro module** `L(h, c) = M(h, c) / vermaMaxSubmodule K h c`. -/
abbrev SimpleHighestWeightModule (h c : K) :=
  VermaModule K h c ⧸ vermaMaxSubmodule K h c

/-- Canonical highest-weight vector of `SimpleHighestWeightModule K h c`. -/
noncomputable def simpleHWGen (h c : K) : SimpleHighestWeightModule K h c :=
  LieSubmodule.Quotient.mk' (vermaMaxSubmodule K h c) (vermaGen K h c)

@[simp] theorem lie_pos_simpleHWGen (h c : K) {i : ℕ} (hi : 1 ≤ i) :
    ⁅gen K (i : ℤ), simpleHWGen K h c⁆ = 0 := by
  rw [simpleHWGen, ← LieModuleHom.map_lie, lie_pos_vermaGen K h c hi, map_zero]

theorem simpleHWGen_ne_zero (h c : K) : simpleHWGen K h c ≠ 0 := fun h0 ↦
  vermaGen_notMem_vermaMaxSubmodule K h c
    ((LieSubmodule.Quotient.mk_eq_zero (vermaMaxSubmodule K h c)).mp h0)

/-- `SimpleHighestWeightModule K h c` is irreducible for all `h, c : K`. -/
instance instIsIrreducibleSimpleHighestWeightModule (h c : K) :
    LieModule.IsIrreducible K (VirasoroAlgebra K) (SimpleHighestWeightModule K h c) := by
  have _ : Nontrivial (SimpleHighestWeightModule K h c) :=
    ⟨⟨simpleHWGen K h c, 0, simpleHWGen_ne_zero K h c⟩⟩
  refine LieModule.IsIrreducible.mk fun P hP_ne_bot ↦ ?_
  let Q := P.comap (LieSubmodule.Quotient.mk' (vermaMaxSubmodule K h c))
  obtain ⟨q, hqP, hq_ne⟩ : ∃ q ∈ P, q ≠ 0 := by
    by_contra hall
    exact hP_ne_bot ((LieSubmodule.eq_bot_iff P).mpr fun z hz ↦ Classical.not_not.mp fun hne ↦
      hall ⟨z, hz, hne⟩)
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hm_not : m ∉ vermaMaxSubmodule K h c := fun hm ↦
    hq_ne ((LieSubmodule.Quotient.mk_eq_zero (vermaMaxSubmodule K h c)).mpr hm)
  have hle : vermaMaxSubmodule K h c ≤ Q := fun z hz ↦ by
    change LieSubmodule.Quotient.mk' _ z ∈ P
    rw [(LieSubmodule.Quotient.mk_eq_zero _).mpr hz]; exact P.zero_mem
  have hlt : vermaMaxSubmodule K h c < Q :=
    lt_of_le_of_ne hle fun heq ↦ hm_not (heq ▸ hqP)
  have hQ_top : Q = ⊤ := (vermaMaxSubmodule_isCoatom K h c).2 Q hlt
  ext y; simp only [LieSubmodule.mem_top, iff_true]
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hwQ : w ∈ Q := by rw [hQ_top]; trivial
  exact hwQ

private abbrev TrivVirMod := HighestWeightChar K 0

private instance instLieRingModuleTrivVirMod :
    LieRingModule (VirasoroAlgebra K) (TrivVirMod K) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie _ _ _ := by simp

private instance instLieModuleTrivVirMod :
    LieModule K (VirasoroAlgebra K) (TrivVirMod K) where
  smul_lie _ _ _ := by change (0 : TrivVirMod K) = _ • (0 : TrivVirMod K); rw [smul_zero]
  lie_smul _ _ _ := by change (0 : TrivVirMod K) = _ • (0 : TrivVirMod K); rw [smul_zero]

/-- **Reducibility of `VermaModule K 0 0`**: `M(0, 0)` is not irreducible, since
`⁅gen K (-1), vermaGen K 0 0⁆ ≠ 0` lies in the kernel of the augmentation onto the trivial 1D
`VirasoroAlgebra K`-module. -/
theorem not_isIrreducible_verma_zero_zero :
    ¬ LieModule.IsIrreducible K (VirasoroAlgebra K) (VermaModule K 0 0) := by
  intro hirr
  let trivHom : VermaModule K 0 0 →ₗ⁅K,VirasoroAlgebra K⁆ TrivVirMod K :=
    inducedCentralLift (K := K) (θ := 0) (M := TrivVirMod K)
      (fun m ↦ by rw [zero_smul]; rfl) LinearMap.id fun x n ↦ by
        apply HighestWeightChar.ext
        change ((x.1.toFinsupp (some 0) * 0) * n.val) = 0; ring
  have hker_ne_top : trivHom.ker ≠ ⊤ := fun htop ↦ by
    have hmem : vermaGen K 0 0 ∈ trivHom.ker := htop ▸ trivial
    rw [LieModuleHom.mem_ker, vermaGen_def, inducedCentralLift_include] at hmem
    exact one_ne_zero (congrArg HighestWeightChar.val hmem)
  let v1 := ⁅gen K (-1), vermaGen K 0 0⁆
  have hv1_ne : v1 ≠ 0 := by
    have hv1_eq : v1 = actNegWord (0 : K) [NegModeExp.ofPosNat 1 le_rfl]
        (⟨1⟩ : HighestWeightChar K 0) := by
      rw [actNegWord_cons, actNegWord_nil, NegModeExp.ofPosNat_def, Nat.cast_one, ← vermaGen_def]
    intro h0
    have hcoord := congrArg (fun z ↦ vermaPBWEquiv K 0 0 z
      (Finsupp.single (NegModeExp.ofPosNat 1 le_rfl) 1)) h0
    rw [hv1_eq, map_zero, Finsupp.zero_apply] at hcoord
    dsimp only [vermaPBWEquiv, LinearEquiv.trans_apply] at hcoord
    rw [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply, pbwEquiv_actNegWord_apply]
      at hcoord
    have hnw : negWord K [NegModeExp.ofPosNat 1 le_rfl] =
        (negBasis K).pbwBasis (Finsupp.single (NegModeExp.ofPosNat 1 le_rfl) 1) := by
      rw [Module.Basis.pbwBasis_single, pow_one, negWord_cons, negWord_nil, mul_one]
    rw [hnw, (negBasis K).pbwBasis.repr_self, Finsupp.single_eq_same, one_smul,
      HighestWeightChar.equiv_apply] at hcoord
    exact one_ne_zero hcoord
  have hv1_ker : v1 ∈ trivHom.ker := by
    rw [LieModuleHom.mem_ker, trivHom.map_lie]; rfl
  have hker_ne_bot : trivHom.ker ≠ ⊥ := fun hbot ↦ by
    rw [hbot, LieSubmodule.mem_bot] at hv1_ker; exact hv1_ne hv1_ker
  rcases (@IsSimpleOrder.eq_bot_or_eq_top _ _ _ hirr trivHom.ker) with h | h
  · exact hker_ne_bot h
  · exact hker_ne_top h

/-- **Sharpness `M(0, 0) ≇ L(0, 0)`**: `VermaModule K 0 0` is not isomorphic as a
`VirasoroAlgebra K`-module to `SimpleHighestWeightModule K 0 0`. -/
theorem not_nonempty_verma_equiv_simple_zero_zero :
    ¬ Nonempty (VermaModule K 0 0 ≃ₗ⁅K,VirasoroAlgebra K⁆ SimpleHighestWeightModule K 0 0) := by
  rintro ⟨e⟩
  refine not_isIrreducible_verma_zero_zero K (LieModule.IsIrreducible.mk fun P hP ↦ ?_)
  have hmap_ne_bot : P.map e.toLieModuleHom ≠ ⊥ := fun hbot ↦ by
    obtain ⟨x, hxP, hx_ne⟩ : ∃ x ∈ P, x ≠ 0 := by
      by_contra hall
      exact hP ((LieSubmodule.eq_bot_iff P).mpr fun z hz ↦ Classical.not_not.mp fun hne ↦
        hall ⟨z, hz, hne⟩)
    have hmem : e x ∈ P.map e.toLieModuleHom := ⟨x, hxP, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hx_ne (e.injective (hmem.trans e.map_zero.symm))
  have hmap_top : P.map e.toLieModuleHom = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne_bot
  ext x; simp only [LieSubmodule.mem_top, iff_true]
  have hex : e x ∈ P.map e.toLieModuleHom := by rw [hmap_top]; trivial
  obtain ⟨y, hyP, hy_eq⟩ := hex
  exact (e.injective hy_eq) ▸ hyP

/-- Intrinsic predicate that a `VirasoroAlgebra K`-module `L` is isomorphic to a simple
highest-weight module `SimpleHighestWeightModule K h c` for some `(h, c) : K × K`. -/
def IsSimpleHighestWeightModule (L : Type*) [AddCommGroup L] [Module K L]
    [LieRingModule (VirasoroAlgebra K) L] : Prop :=
  ∃ h c : K, Nonempty (SimpleHighestWeightModule K h c ≃ₗ⁅K,VirasoroAlgebra K⁆ L)

theorem isSimpleHighestWeightModule_def (L : Type*) [AddCommGroup L] [Module K L]
    [LieRingModule (VirasoroAlgebra K) L] :
    IsSimpleHighestWeightModule K L ↔
      ∃ h c : K, Nonempty (SimpleHighestWeightModule K h c ≃ₗ⁅K,VirasoroAlgebra K⁆ L) := by rfl

/-- An irreducible `VirasoroAlgebra K`-module `L` is a simple highest-weight module if and only if
it contains a nonzero highest-weight vector `v ≠ 0` of some weight `(h, c)`. -/
theorem isSimpleHighestWeightModule_iff {L : Type*} [AddCommGroup L] [Module K L]
    [LieRingModule (VirasoroAlgebra K) L] [LieModule K (VirasoroAlgebra K) L]
    [LieModule.IsIrreducible K (VirasoroAlgebra K) L] :
    IsSimpleHighestWeightModule K L ↔
      ∃ (h c : K) (v : L), v ≠ 0 ∧ ⁅central K, v⁆ = c • v ∧ ⁅gen K 0, v⁆ = h • v ∧
        ∀ i : ℕ, 1 ≤ i → ⁅gen K (i : ℤ), v⁆ = 0 := by
  rw [isSimpleHighestWeightModule_def]
  constructor
  · rintro ⟨h, c, ⟨e⟩⟩
    refine ⟨h, c, e (simpleHWGen K h c),
      fun h0 ↦ simpleHWGen_ne_zero K h c (e.injective (h0.trans e.map_zero.symm)), ?_, ?_, ?_⟩
    · have hm : e ⁅central K, simpleHWGen K h c⁆ = ⁅central K, e (simpleHWGen K h c)⁆ := e.map_lie'
      rw [← hm, simpleHWGen, ← LieModuleHom.map_lie, lie_central_inducedCentral, map_smul]
      exact e.map_smul _ _
    · have hm : e ⁅gen K 0, simpleHWGen K h c⁆ = ⁅gen K 0, e (simpleHWGen K h c)⁆ := e.map_lie'
      rw [← hm, simpleHWGen, ← LieModuleHom.map_lie, lie_gen_zero_vermaGen, map_smul]
      exact e.map_smul _ _
    · intro i hi
      have hm : e ⁅gen K (i : ℤ), simpleHWGen K h c⁆ = ⁅gen K (i : ℤ), e (simpleHWGen K h c)⁆ :=
        e.map_lie'
      rw [← hm, simpleHWGen, ← LieModuleHom.map_lie, lie_pos_vermaGen K h c hi, map_zero]
      exact e.map_zero
  · rintro ⟨h, c, v, hv_ne, hc_v, hh_v, hann_v⟩
    have hc_all : ∀ m : L, ⁅central K, m⁆ = c • m := by
      let S : LieSubmodule K (VirasoroAlgebra K) L :=
        { carrier := {m : L | ⁅central K, m⁆ = c • m}
          zero_mem' := by simp
          add_mem' {a b} ha hb := by change ⁅central K, a + b⁆ = _; rw [lie_add, ha, hb, smul_add]
          smul_mem' r {a} ha := by change ⁅central K, r • a⁆ = _; rw [lie_smul, ha, smul_comm]
          lie_mem {x a} ha := by
            change ⁅central K, ⁅x, a⁆⁆ = c • ⁅x, a⁆
            rw [leibniz_lie, lie_central_left, zero_lie, zero_add, ha, lie_smul] }
      have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ hv_ne (by
        have hvS : v ∈ S := hc_v; rwa [hbot, LieSubmodule.mem_bot] at hvS)
      have hS_top : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne_bot
      intro m; have hmS : m ∈ S := hS_top ▸ trivial; exact hmS
    let fLin : HighestWeightChar K h →ₗ[K] L :=
      (LinearMap.toSpanSingleton K L v).comp (HighestWeightChar.equiv K h).toLinearMap
    have hf_lie : ∀ (x : nonnegSubalgebra K) (n : HighestWeightChar K h),
        fLin ⁅x, n⁆ = ⁅(x : VirasoroAlgebra K), fLin n⁆ := fun x n ↦ by
      have hx : x.1 ∈ Submodule.span K (basis K '' {idx | ∃ i ≥ 0, idx = some i}) := by
        rw [← nonnegSubalgebra_def]; exact x.2
      change ((x.1.toFinsupp (some 0) * h) * n.val) • v = ⁅x.1, n.val • v⁆
      rw [lie_smul, mul_comm _ n.val, mul_smul, mul_comm _ h, mul_smul]
      congr 1
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by
          rw [toFinsupp_add, Finsupp.add_apply, add_smul, smul_add, add_lie, ← ha, ← hb])
        (fun r a _ ha ↦ by
          rw [toFinsupp_smul, Finsupp.smul_apply, smul_assoc, smul_comm h r, smul_lie, ← ha]) hx
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rw [basis_some]
      by_cases hi0 : i = 0
      · subst hi0; simp [hh_v]
      · have hipos : 1 ≤ i.toNat := by omega
        have hieq : (i.toNat : ℤ) = i := by omega
        rw [toFinsupp_gen, Finsupp.single_eq_of_ne (by intro hc; injection hc; omega), zero_smul,
          ← hieq, hann_v i.toNat hipos, smul_zero]
    let Φ := inducedCentralLift K hc_all fLin hf_lie
    have hΦ_gen : Φ (vermaGen K h c) = v := by
      rw [vermaGen_def, inducedCentralLift_include]; simp [fLin]
    have hrange_ne_bot : Φ.range ≠ ⊥ := fun hbot ↦ hv_ne (by
      have hmem : v ∈ Φ.range := ⟨vermaGen K h c, hΦ_gen⟩
      rwa [hbot, LieSubmodule.mem_bot] at hmem)
    have hrange_top : Φ.range = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top Φ.range).resolve_left hrange_ne_bot
    have hΦ_surj : Function.Surjective Φ := fun y ↦ by
      have hy : y ∈ Φ.range := by rw [hrange_top]; trivial
      exact hy
    have hker_ne_top : Φ.ker ≠ ⊤ := fun htop ↦ hv_ne (by
      have hmem : vermaGen K h c ∈ Φ.ker := htop ▸ trivial
      rw [LieModuleHom.mem_ker, hΦ_gen] at hmem; exact hmem)
    have hker_le : Φ.ker ≤ vermaMaxSubmodule K h c := le_vermaMaxSubmodule_of_ne_top K hker_ne_top
    have hker_eq : vermaMaxSubmodule K h c = Φ.ker := by
      by_contra hne
      have hlt : Φ.ker < vermaMaxSubmodule K h c := lt_of_le_of_ne hker_le (Ne.symm hne)
      obtain ⟨z, hzMax, hz_not_ker⟩ := IsConcreteLE.exists_of_lt hlt
      let Msub : LieSubmodule K (VirasoroAlgebra K) L := (vermaMaxSubmodule K h c).map Φ
      have hM_ne_bot : Msub ≠ ⊥ := fun hbot ↦ hz_not_ker (by
        have hmem : Φ z ∈ Msub := ⟨z, hzMax, rfl⟩
        rwa [hbot, LieSubmodule.mem_bot, ← LieModuleHom.mem_ker] at hmem)
      have hM_top : Msub = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Msub).resolve_left hM_ne_bot
      have hvM : v ∈ Msub := by rw [hM_top]; trivial
      obtain ⟨u, huMax, hu_eq⟩ := hvM
      change Φ u = v at hu_eq
      have hdiff_ker : vermaGen K h c - u ∈ Φ.ker := by
        rw [LieModuleHom.mem_ker, map_sub, hΦ_gen, hu_eq, sub_self]
      have hgen_max : vermaGen K h c ∈ vermaMaxSubmodule K h c := by
        have hadd := (vermaMaxSubmodule K h c).add_mem (hker_le hdiff_ker) huMax
        rwa [sub_add_cancel] at hadd
      exact vermaGen_notMem_vermaMaxSubmodule K h c hgen_max
    have hker_lin : (vermaMaxSubmodule K h c).toSubmodule = LinearMap.ker Φ.toLinearMap :=
      congrArg LieSubmodule.toSubmodule hker_eq
    let fQ : SimpleHighestWeightModule K h c →ₗ[K] L :=
      (vermaMaxSubmodule K h c).toSubmodule.liftQ Φ.toLinearMap hker_lin.le
    have hfQ_inj : Function.Injective fQ := LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot _ _ _ hker_lin.ge)
    have hfQ_surj : Function.Surjective fQ := fun y ↦ by
      obtain ⟨u, rfl⟩ := hΦ_surj y
      exact ⟨Submodule.Quotient.mk u, Submodule.liftQ_apply _ _ u⟩
    let eLin : SimpleHighestWeightModule K h c ≃ₗ[K] L :=
      LinearEquiv.ofBijective fQ ⟨hfQ_inj, hfQ_surj⟩
    refine ⟨h, c, ⟨{ eLin with
      toFun := eLin
      map_lie' := fun {x m} ↦ by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        exact Φ.map_lie x u }⟩⟩

end VermaAndSimple

end VirasoroAlgebra
