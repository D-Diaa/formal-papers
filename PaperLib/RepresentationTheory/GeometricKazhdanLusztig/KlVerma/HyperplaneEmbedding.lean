module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.DeformedHyperplane
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.MathieuTwist

import TauCeti.Algebra.Lie.Basis.Borel
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
import TauCeti.Algebra.Lie.Weights.Root.String
import TauCeti.LinearAlgebra.RootSystem.Lowering
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Codimension-1 Verma Embeddings over Hyperplane Fields

Using Mathieu's localization-and-twisting functor from `MathieuTwist.lean` and the hyperplane
fiber results from `DeformedHyperplane.lean`, this module proves the codimension-1 Verma
embedding theorem:

* `LieModule.exists_injective_hom_hyperplaneVerma`: for a dominant integral weight `lam`,
  positive root `α`, and Weyl group element `w` with `w⁻¹(α) > 0`, there exists an injective
  `(L_α ⊗[K] U(L))`-linear homomorphism
  `HyperplaneVerma b B α ((s_α * w) · lam) →ₗ[L_α ⊗[K] U(L)] HyperplaneVerma b B α (w · lam)`.
-/

public section

open LieAlgebra Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace LieModule

universe u v

/-! ### 1. Simple-Root `sl₂` Singular Vectors, Nilpotency of `ad f`, and Injectivity on Vermas -/

section SimpleRootSingular

variable {K : Type} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

omit [IsAlgClosed K] in
private lemma charZero_of_algebra_field (F : Type*) [Field F] [Algebra K F] : CharZero F :=
  ⟨fun m n h ↦ Nat.cast_injective (R := K)
    ((algebraMap K F).injective (by simpa only [map_natCast] using h))⟩

omit [Field K] [CharZero K] [IsAlgClosed K] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] in
/-- Standard `sl₂` identity for a triple `(h, e, f)` acting on a vector `v` of `h`-weight `c`. -/
private lemma sl2_e_f_pow {F : Type*} [Field F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    {h e f : L} (hsl2 : IsSl2Triple h e f) {v : M} {c : F} (hv : ⁅h, v⁆ = c • v) :
    let T : Module.End F M :=
      { toFun := fun m ↦ ⁅f, m⁆
        map_add' := fun m₁ m₂ ↦ lie_add f m₁ m₂
        map_smul' := fun a m ↦ hFsmul a f m }
    (∀ k : ℕ, ⁅h, (T ^ k) v⁆ = (c - (2 : F) * (k : F)) • (T ^ k) v) ∧
    (∀ k : ℕ, ⁅e, (T ^ (k + 1)) v⁆ =
      (T ^ (k + 1)) ⁅e, v⁆ + (((k + 1 : ℕ) : F) * (c - (k : F))) • (T ^ k) v) := by
  intro T
  have hh_pow : ∀ k : ℕ, ⁅h, (T ^ k) v⁆ = (c - (2 : F) * (k : F)) • (T ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have hpow : (T ^ (k + 1)) v = ⁅f, (T ^ k) v⁆ := by rw [pow_succ', mul_apply_eq_comp]; rfl
      have hcomm : ⁅h, ⁅f, (T ^ k) v⁆⁆ = ⁅⁅h, f⁆, (T ^ k) v⁆ + ⁅f, ⁅h, (T ^ k) v⁆⁆ := by
        rw [lie_lie]; abel
      rw [hpow, hcomm, hsl2.lie_h_f_nsmul, ih, hFsmul, show ⁅-(2 • f), (T ^ k) v⁆ =
        -(2 : F) • ⁅f, (T ^ k) v⁆ by rw [neg_lie, two_smul, add_lie, neg_smul, two_smul F],
        ← add_smul]
      congr 1; push_cast; ring
  refine ⟨hh_pow, fun k ↦ ?_⟩
  induction k with
  | zero =>
    have hcomm : ⁅e, ⁅f, v⁆⁆ = ⁅⁅e, f⁆, v⁆ + ⁅f, ⁅e, v⁆⁆ := by rw [lie_lie]; abel
    rw [show (T ^ 1) v = ⁅f, v⁆ by simp [T], hcomm, hsl2.lie_e_f, hv]
    simp only [zero_add, pow_one, pow_zero, one_apply_eq_self, Nat.cast_zero, sub_zero,
      Nat.cast_one, one_mul]; rw [add_comm]; rfl
  | succ k ih =>
    have hcomm : ⁅e, ⁅f, (T ^ (k + 1)) v⁆⁆ =
        ⁅⁅e, f⁆, (T ^ (k + 1)) v⁆ + ⁅f, ⁅e, (T ^ (k + 1)) v⁆⁆ := by rw [lie_lie]; abel
    rw [show (T ^ (k + 2)) v = ⁅f, (T ^ (k + 1)) v⁆ by rw [pow_succ', mul_apply_eq_comp]; rfl,
      hcomm, hsl2.lie_e_f, hh_pow (k + 1), ih, lie_add, hFsmul,
      show ⁅f, (T ^ (k + 1)) ⁅e, v⁆⁆ = (T ^ (k + 2)) ⁅e, v⁆ by
        symm; rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ', mul_apply_eq_comp]; rfl,
      show ⁅f, (T ^ k) v⁆ = (T ^ (k + 1)) v by symm; rw [pow_succ', mul_apply_eq_comp]; rfl,
      add_comm ((c - 2 * ((k + 1 : ℕ) : F)) • (T ^ (k + 1)) v), add_assoc, ← add_smul]
    congr 2; push_cast; ring

/-- Any negative root vector `f ∈ rootSpace H (-β)` (`β : H.root`) has nilpotent adjoint
operator `ad K L f`. -/
private lemma exists_ad_pow_eq_zero_of_mem_neg_rootSpace (β : H.root) {f : L}
    (hf : f ∈ rootSpace H (-((β : Weight K H L) : H → K))) :
    ∃ N : ℕ, ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0 := by
  classical
  have hβ0 : ((β : Weight K H L) : H → K) ≠ 0 := H.isNonZero_coe_root β
  have hkill_weight (χ : Weight K H L) :
      ∃ N : ℕ, ∀ y ∈ genWeightSpace L (χ : H → K), ((LieAlgebra.ad K L f) ^ N) y = 0 := by
    have hinj : Function.Injective
        (fun n : ℕ ↦ (χ : H → K) - (n : K) • ((β : Weight K H L) : H → K)) := fun m n hmn ↦ by
      have hdiff : ((m : K) - (n : K)) • ((β : Weight K H L) : H → K) = 0 := by
        rw [sub_smul]; exact sub_eq_zero.mpr (by
          have := congrArg (fun g ↦ (χ : H → K) - g) hmn; simpa using this)
      exact Nat.cast_injective (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hβ0))
    have hfin : Set.Finite {φ : H → K | genWeightSpace L φ ≠ ⊥} :=
      (Set.finite_range (fun ψ : Weight K H L ↦ (ψ : H → K))).subset fun φ hφ ↦ ⟨⟨φ, hφ⟩, rfl⟩
    have hnot : ∃ n : ℕ,
        genWeightSpace L ((χ : H → K) - (n : K) • ((β : Weight K H L) : H → K)) = ⊥ := by
      by_contra hall; push Not at hall
      exact (Set.infinite_range_of_injective hinj) (hfin.subset (Set.range_subset_iff.mpr hall))
    obtain ⟨n, hn⟩ := hnot
    refine ⟨n, fun y hy ↦ ?_⟩
    have hmem : ∀ k : ℕ, ((LieAlgebra.ad K L f) ^ k) y ∈
        genWeightSpace L ((χ : H → K) - (k : K) • ((β : Weight K H L) : H → K)) := fun k ↦ by
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        have h1 := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L
          (-((β : Weight K H L) : H → K)) ((χ : H → K) - (k : K) • ((β : Weight K H L) : H → K))
          hf ih
        rwa [show -((β : Weight K H L) : H → K) + ((χ : H → K) - (k : K) •
          ((β : Weight K H L) : H → K)) = (χ : H → K) - ((k + 1 : ℕ) : K) •
            ((β : Weight K H L) : H → K) by ext x; simp [add_smul]; ring] at h1
    have hmemn := hmem n; rwa [hn] at hmemn
  choose Nχ hNχ using hkill_weight
  refine ⟨Finset.univ.sup Nχ, fun y ↦ ?_⟩
  let S : Submodule K L := LinearMap.ker ((LieAlgebra.ad K L f) ^ (Finset.univ.sup Nχ + 1))
  suffices htop : S = ⊤ by
    have hy : y ∈ S := by rw [htop]; exact Submodule.mem_top
    exact hy
  rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := K) (L := H) (M := L),
    ← LieModule.iSup_genWeightSpace_eq_top' K H L, LieSubmodule.iSup_toSubmodule, iSup_le_iff]
  intro χ z hz
  have hle : Nχ χ ≤ Finset.univ.sup Nχ + 1 :=
    (Finset.le_sup (f := Nχ) (Finset.mem_univ χ)).trans (Nat.le_succ _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  change ((LieAlgebra.ad K L f) ^ (Finset.univ.sup Nχ + 1)) z = 0
  rw [hd, add_comm, pow_add, mul_apply_eq_comp, hNχ χ z hz, map_zero]

/-- Left action of any nonzero `f ∈ negativeNilradical H b` on `DeformedVerma b F μ` is injective
when `F` is a field. -/
private lemma lie_f_injective_deformedVerma (b : (IsKilling.rootSystem H).Base)
    (F : Type u) [Field F] [Algebra K F] (μ : H →ₗ[K] F)
    (f : negativeNilradical H b) (hf : f ≠ 0) :
    Function.Injective fun m : DeformedVerma b F μ ↦ ⁅(f : L), m⁆ := by
  let _ : Module.Free K (negativeNilradical H b) := Module.Free.of_divisionRing K _
  have hιf : _root_.UniversalEnvelopingAlgebra.ι K f ≠ 0 := fun h0 ↦
    hf (TauCeti.UniversalEnvelopingAlgebra.ι_injective K (negativeNilradical H b)
      (by rwa [map_zero]))
  let mulL : _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b) →ₗ[K]
      _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b) :=
    LinearMap.mulLeft K (_root_.UniversalEnvelopingAlgebra.ι K f)
  have hmulL : Function.Injective mulL := fun u₁ u₂ h ↦ by
    change _root_.UniversalEnvelopingAlgebra.ι K f * u₁ =
      _root_.UniversalEnvelopingAlgebra.ι K f * u₂ at h
    exact mul_left_cancel₀ hιf h
  have hlt : Function.Injective (LinearMap.lTensor F mulL) :=
    Module.Flat.lTensor_preserves_injective_linearMap mulL hmulL
  have hcomm : ∀ x : F ⊗[K] _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b),
      ⁅(f : L), deformedVermaEquiv b F μ x⁆ =
        deformedVermaEquiv b F μ (LinearMap.lTensor F mulL x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
      rw [LinearMap.lTensor_tmul, deformedVermaEquiv_tmul, deformedVermaEquiv_tmul]
      change ⁅(f : L), (a ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl u) •
        deformedVermaGenerator b F μ⁆ = _
      rw [deformedVerma_lie_def, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 2
      change _root_.UniversalEnvelopingAlgebra.ι K ((negativeNilradical H b).incl f) * _ = _
      have hmapι : UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl
          (_root_.UniversalEnvelopingAlgebra.ι K f) =
          _root_.UniversalEnvelopingAlgebra.ι K ((negativeNilradical H b).incl f) := by
        simp
      rw [← hmapι]
      exact (map_mul (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl) _ _).symm
    | add x y hx hy => simp [map_add, lie_add, hx, hy]
  intro m₁ m₂ hm
  have h1 := congrArg (deformedVermaEquiv b F μ).symm hm
  dsimp only at h1
  rw [← (deformedVermaEquiv b F μ).apply_symm_apply m₁,
    ← (deformedVermaEquiv b F μ).apply_symm_apply m₂, hcomm, hcomm,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h1
  exact (deformedVermaEquiv b F μ).symm.injective (hlt h1)

/-- Extract a Chevalley basis `BL : LieAlgebra.Basis b.support H` with explicit coroot and
root-space identifications and `positiveNilradical H b = lieSpan (range BL.e)`. -/
private lemma exists_basis_with_rootSpaces (b : (IsKilling.rootSystem H).Base) :
    ∃ BL : LieAlgebra.Basis b.support H,
      (∀ i, BL.h i = ((IsKilling.rootSystem H).coroot i : L)) ∧
      (∀ i, BL.e i ∈ rootSpace H ((i.1 : Weight K H L) : H → K)) ∧
      (∀ i, BL.f i ∈ rootSpace H (-((i.1 : Weight K H L) : H → K))) ∧
      positiveNilradical H b = LieSubalgebra.lieSpan K L (Set.range BL.e) := by
  obtain ⟨BL, hA, hh⟩ := LieAlgebra.exists_basis_of_base b
  have hbaseSupp (i : b.support) : BL.baseSupp i = (IsKilling.rootSystem H).root i := by
    refine b.toCoweightBasis.ext fun j ↦ ?_
    rw [b.toCoweightBasis_apply]
    have he_mem := TauCeti.lieBasis_e_mem_rootSpace BL i
    have hlie1 : ⁅BL.h j, BL.e i⁆ =
        (BL.baseSupp i ((IsKilling.rootSystem H).coroot j)) • BL.e i := by
      rw [hh j, ← LieSubalgebra.coe_bracket_of_module,
        IsKilling.lie_eq_smul_of_mem_rootSpace he_mem]
    have hlie2 : ⁅BL.h j, BL.e i⁆ = ((BL.A i j : ℤ) : K) • BL.e i := by
      rw [Int.cast_smul_eq_zsmul K, BL.lie_h_e i j]
    have heq : BL.baseSupp i ((IsKilling.rootSystem H).coroot j) = ((BL.A i j : ℤ) : K) :=
      smul_left_injective K (BL.sl2 i).e_ne_zero (hlie1.symm.trans hlie2)
    rw [heq, hA]
    have hcm : ((b.cartanMatrix i j : ℤ) : K) =
        (IsKilling.rootSystem H).root i ((IsKilling.rootSystem H).coroot j) := by
      rw [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
        show ((IsKilling.rootSystem H).pairingIn ℤ i j : K) =
          algebraMap ℤ K ((IsKilling.rootSystem H).pairingIn ℤ i j) by simp,
        RootPairing.algebraMap_pairingIn, IsKilling.rootSystem_coroot_apply,
        IsKilling.rootSystem_pairing_apply, ← IsKilling.rootSystem_coroot_apply]
      rfl
    exact hcm
  have he (i : b.support) : BL.e i ∈ rootSpace H ((i.1 : Weight K H L) : H → K) := by
    have h1 := TauCeti.lieBasis_e_mem_rootSpace BL i
    have hfun : (BL.baseSupp i : H → K) = ((i.1 : Weight K H L) : H → K) := by
      rw [hbaseSupp i]; rfl
    rwa [hfun] at h1
  have hf (i : b.support) : BL.f i ∈ rootSpace H (-((i.1 : Weight K H L) : H → K)) := by
    have h1 := TauCeti.lieBasis_f_mem_rootSpace BL i
    have hfun : (BL.baseSupp i : H → K) = ((i.1 : Weight K H L) : H → K) := by
      rw [hbaseSupp i]; rfl
    rwa [hfun] at h1
  have hpos_eq : positiveNilradical H b = LieSubalgebra.lieSpan K L (Set.range BL.e) := by
    apply le_antisymm
    · rw [TauCeti.positiveNilradical_le_iff]
      intro α hα
      refine ((mem_posRoots (IsKilling.rootSystem H) b α).mp hα).induction_on_add
        (p := fun γ ↦ ∀ x ∈ rootSpace H ((γ : Weight K H L) : H → K),
          x ∈ LieSubalgebra.lieSpan K L (Set.range BL.e)) ?_ ?_
      · intro j hj x hx
        have hsp := IsKilling.toSubmodule_rootSpace_eq_span (j : Weight K H L)
          (H.isNonZero_coe_root j) (BL.e ⟨j, hj⟩) (BL.sl2 ⟨j, hj⟩).e_ne_zero (he ⟨j, hj⟩)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by rwa [← hsp])
        exact Submodule.smul_mem _ c (LieSubalgebra.subset_lieSpan ⟨⟨j, hj⟩, rfl⟩)
      · intro i k j hsum ih_i hk z hz
        have hfun : ((j : Weight K H L) : H → K) =
            ((k : Weight K H L) : H → K) + ((i : Weight K H L) : H → K) := by
          ext h; have h1 := congrArg (fun f : Dual K H ↦ f h) hsum
          change Weight.toLinear K H L (j : Weight K H L) h =
            Weight.toLinear K H L (i : Weight K H L) h +
              Weight.toLinear K H L (k : Weight K H L) h at h1
          rw [Weight.toLinear_apply, Weight.toLinear_apply, Weight.toLinear_apply] at h1
          simp only [Pi.add_apply]; linear_combination h1
        have hki_ne : ((k : Weight K H L) : H → K) + ((i : Weight K H L) : H → K) ≠ 0 := by
          rw [← hfun]; exact H.isNonZero_coe_root j
        have hki_bot :
            rootSpace H (((k : Weight K H L) : H → K) + ((i : Weight K H L) : H → K)) ≠ ⊥ := by
          rw [← hfun]; exact (j : Weight K H L).genWeightSpace_ne_bot
        obtain ⟨y, hy, rfl⟩ := TauCeti.exists_mem_rootSpace_lie_eq (H.isNonZero_coe_root k)
          (H.isNonZero_coe_root i) hki_ne hki_bot (he ⟨k, hk⟩) (BL.sl2 ⟨k, hk⟩).e_ne_zero
          (hfun ▸ hz)
        exact LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan ⟨⟨k, hk⟩, rfl⟩) (ih_i y hy)
    · rw [LieSubalgebra.lieSpan_le, Set.range_subset_iff]
      intro i
      exact TauCeti.mem_positiveNilradical_of_mem_rootSpace H b
        (TauCeti.support_subset_posRoots (IsKilling.rootSystem H) b i.2) (he i)
  exact ⟨BL, hh, he, hf, hpos_eq⟩

/-- Scalar multiplication by `F` commutes with the Lie algebra action on `DeformedVerma b F μ`. -/
private lemma lie_smul_deformedVerma (b : (IsKilling.rootSystem H).Base)
    (F : Type u) [Field F] [Algebra K F] (μ : H →ₗ[K] F)
    (a : F) (x : L) (v : DeformedVerma b F μ) :
    ⁅x, a • v⁆ = a • ⁅x, v⁆ := by
  rw [deformedVerma_lie_def, deformedVerma_lie_def, ← algebraMap_smul (F ⊗[K] U) a,
    smul_smul, ← algebraMap_smul (F ⊗[K] U) a, smul_smul,
    Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul]

/-- **Simple-root `sl₂` singular vector**: if `α ∈ b.support` and `μ (coroot α) = ((m - 1 : ℕ) : F)`
with `0 < m`, then `DeformedVerma b F μ` contains a nonzero singular vector of weight
`μ - m • RS.root α`. -/
private lemma exists_singular_vector_simple_root (b : (IsKilling.rootSystem H).Base)
    (F : Type u) [Field F] [Algebra K F] (μ : H →ₗ[K] F)
    {α : H.root} (hα : α ∈ b.support) {m : ℕ} (hm : 0 < m)
    (hμ : μ ((IsKilling.rootSystem H).coroot α) = ((m - 1 : ℕ) : F)) :
    ∃ v : DeformedVerma b F μ, v ≠ 0 ∧
      (∀ h : H, ⁅(h : L), v⁆ =
        (μ h - algebraMap K F ((m • (IsKilling.rootSystem H).root α) h)) • v) ∧
      (∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) := by
  obtain ⟨BL, hh, _, hf, hpos_eq⟩ := exists_basis_with_rootSpaces b
  let iα : b.support := ⟨α, hα⟩
  have hf_rs : BL.f iα ∈ rootSpace H (-((α : Weight K H L) : H → K)) := hf iα
  have hf_mem : BL.f iα ∈ negativeNilradical H b :=
    TauCeti.mem_negativeNilradical_of_mem_rootSpace H b
      (TauCeti.neg_mem_negRoots_of_mem_posRoots b
        (TauCeti.support_subset_posRoots (IsKilling.rootSystem H) b hα))
      (by
        convert hf_rs using 2
        ext h; rw [Weight.toLinear_apply, LieAlgebra.IsKilling.val_neg_root]; rfl)
  have hf_ne : (⟨BL.f iα, hf_mem⟩ : negativeNilradical H b) ≠ 0 := fun h0 ↦
    (BL.sl2 iα).f_ne_zero (congrArg Subtype.val h0)
  let T : Module.End F (DeformedVerma b F μ) :=
    { toFun := fun v ↦ ⁅BL.f iα, v⁆
      map_add' := fun v₁ v₂ ↦ lie_add (BL.f iα) v₁ v₂
      map_smul' := fun a v ↦ lie_smul_deformedVerma b F μ a (BL.f iα) v }
  have hTinj : Function.Injective T :=
    lie_f_injective_deformedVerma b F μ ⟨BL.f iα, hf_mem⟩ hf_ne
  let v₀ := deformedVermaGenerator b F μ
  refine ⟨(T ^ m) v₀, ?_, ?_, ?_⟩
  · intro h0
    have hpow_inj : ∀ k : ℕ, Function.Injective (T ^ k) := fun k ↦ by
      induction k with
      | zero => exact Function.injective_id
      | succ k ihk => rw [pow_succ', Module.End.mul_eq_comp]; exact hTinj.comp ihk
    exact deformedVermaGenerator_ne_zero b F μ (hpow_inj m (h0.trans (map_zero _).symm))
  · intro h
    have hbracket : ⁅(h : L), BL.f iα⁆ = -((IsKilling.rootSystem H).root α h) • BL.f iα := by
      rw [← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace hf_rs,
        Pi.neg_apply, IsKilling.rootSystem_root_apply, Weight.toLinear_apply]
    have hpow_wt : ∀ k : ℕ, ⁅(h : L), (T ^ k) v₀⁆ =
        (μ h - algebraMap K F ((k • (IsKilling.rootSystem H).root α) h)) • (T ^ k) v₀ := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, one_apply_eq_self, zero_smul, LinearMap.zero_apply, map_zero, sub_zero]
        exact lie_deformedVermaGenerator_eq_smul b F μ h
      | succ k ih =>
        have hstep : (T ^ (k + 1)) v₀ = ⁅BL.f iα, (T ^ k) v₀⁆ := by
          rw [pow_succ', mul_apply_eq_comp]; rfl
        have hcomm : ⁅(h : L), ⁅BL.f iα, (T ^ k) v₀⁆⁆ =
            ⁅⁅(h : L), BL.f iα⁆, (T ^ k) v₀⁆ + ⁅BL.f iα, ⁅(h : L), (T ^ k) v₀⁆⁆ := by
          rw [lie_lie]; abel
        rw [hstep, hcomm, hbracket, smul_lie, ← algebraMap_smul F, ih,
          lie_smul_deformedVerma, ← add_smul]
        congr 1
        simp only [LinearMap.smul_apply, map_neg, map_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          map_add, map_one]
        ring
    exact hpow_wt m
  · let ann : LieSubalgebra K L :=
      { carrier := {x : L | ⁅x, (T ^ m) v₀⁆ = 0}
        add_mem' := fun ha hb ↦ by
          change ⁅_, (T ^ m) v₀⁆ = 0; rw [add_lie, ha, hb, add_zero]
        zero_mem' := by change ⁅(0 : L), (T ^ m) v₀⁆ = 0; rw [zero_lie]
        smul_mem' := fun c _ ha ↦ by
          change ⁅_, (T ^ m) v₀⁆ = 0; rw [smul_lie, ha, smul_zero]
        lie_mem' := fun {x y} hx hy ↦ by
          change ⁅⁅x, y⁆, (T ^ m) v₀⁆ = 0; rw [lie_lie, hx, hy, lie_zero, lie_zero, sub_self] }
    suffices hle : positiveNilradical H b ≤ ann from fun x hx ↦ hle hx
    rw [hpos_eq, LieSubalgebra.lieSpan_le, Set.range_subset_iff]
    intro j
    change ⁅BL.e j, (T ^ m) v₀⁆ = 0
    have he_mem (k : b.support) : BL.e k ∈ positiveNilradical H b := by
      rw [hpos_eq]; exact LieSubalgebra.subset_lieSpan ⟨k, rfl⟩
    by_cases hj : j = iα
    · subst hj
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
      have hh_eq : BL.h iα = ((IsKilling.rootSystem H).coroot α : L) := hh iα
      have hv0_h : ⁅BL.h iα, v₀⁆ = ((m' : ℕ) : F) • v₀ := by
        rw [hh_eq, lie_deformedVermaGenerator_eq_smul, hμ, Nat.succ_sub_one]
      have hsl2_res := (sl2_e_f_pow (lie_smul_deformedVerma b F μ) (BL.sl2 iα) hv0_h).2 m'
      have hev0 : ⁅BL.e iα, v₀⁆ = 0 :=
        lie_deformedVermaGenerator_eq_zero_of_mem_positiveNilradical b F μ (he_mem iα)
      rw [hev0, map_zero, zero_add, sub_self, mul_zero, zero_smul] at hsl2_res
      exact hsl2_res
    · have hcomm_ef : ⁅BL.e j, BL.f iα⁆ = 0 := BL.lie_e_f_ne j iα hj
      have hkill_k : ∀ k : ℕ, ⁅BL.e j, (T ^ k) v₀⁆ = 0 := by
        intro k
        induction k with
        | zero =>
          exact lie_deformedVermaGenerator_eq_zero_of_mem_positiveNilradical b F μ (he_mem j)
        | succ k ih =>
          have hstep : (T ^ (k + 1)) v₀ = ⁅BL.f iα, (T ^ k) v₀⁆ := by
            rw [pow_succ', mul_apply_eq_comp]; rfl
          have hcomm : ⁅BL.e j, ⁅BL.f iα, (T ^ k) v₀⁆⁆ =
              ⁅⁅BL.e j, BL.f iα⁆, (T ^ k) v₀⁆ + ⁅BL.f iα, ⁅BL.e j, (T ^ k) v₀⁆⁆ := by
            rw [lie_lie]; abel
          rw [hstep, hcomm, hcomm_ef, zero_lie, ih, lie_zero, add_zero]
      exact hkill_k m

/-- In `Θ_β(t)(M(ν)[f_β⁻¹])`, if `ν (coroot β) + t + 1 = 0`, then `mk v_ν 0` is a singular vector
of weight `h ↦ ν h + t * β(h)` for `twistAct ... t`. -/
private lemma isSingular_mk_zero_twistAct (b : (IsKilling.rootSystem H).Base)
    (F : Type u) [Field F] [CharZero F] [Algebra K F] (ν : H →ₗ[K] F)
    (BL : LieAlgebra.Basis b.support H)
    (hh : ∀ i, BL.h i = ((IsKilling.rootSystem H).coroot i : L))
    (hf : ∀ i, BL.f i ∈ rootSpace H (-((i.1 : Weight K H L) : H → K)))
    (hpos_eq : positiveNilradical H b = LieSubalgebra.lieSpan K L (Set.range BL.e))
    (iβ : b.support)
    (hFsmul : ∀ (a : F) (x : L) (v : DeformedVerma b F ν), ⁅x, a • v⁆ = a • ⁅x, v⁆)
    (T : Module.End F (DeformedVerma b F ν)) (hTdef : ∀ v, T v = ⁅BL.f iβ, v⁆)
    (hT : Function.Injective T) (N : ℕ) (hN2 : 2 ≤ N)
    (hN : ∀ y : L, ((LieAlgebra.ad K L (BL.f iβ)) ^ (N + 1)) y = 0)
    (t : F) (ht : ν ((IsKilling.rootSystem H).coroot iβ) + t + 1 = 0) :
    let v₀ := LocMod.mk (hT := hT) (deformedVermaGenerator b F ν) 0
    (∀ h : H, twistAct (K := K) hFsmul (BL.f iβ) T hTdef hT N hN t (h : L) v₀ =
      (ν h + t * algebraMap K F ((IsKilling.rootSystem H).root iβ h)) • v₀) ∧
    (∀ x ∈ positiveNilradical H b,
      twistAct (K := K) hFsmul (BL.f iβ) T hTdef hT N hN t x v₀ = 0) := by
  intro v₀
  let fβ := BL.f iβ
  have hf_rs : fβ ∈ rootSpace H (-((iβ.1 : Weight K H L) : H → K)) := hf iβ
  have hh_eq : BL.h iβ = ((IsKilling.rootSystem H).coroot iβ : L) := hh iβ
  have he_mem (k : b.support) : BL.e k ∈ positiveNilradical H b := by
    rw [hpos_eq]; exact LieSubalgebra.subset_lieSpan ⟨k, rfl⟩
  constructor
  · intro h
    have had1 : LieAlgebra.ad K L fβ (h : L) = ((IsKilling.rootSystem H).root iβ h) • fβ := by
      rw [LieAlgebra.ad_apply, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module,
        IsKilling.lie_eq_smul_of_mem_rootSpace hf_rs, Pi.neg_apply, neg_smul, neg_neg,
        IsKilling.rootSystem_root_apply]
      rfl
    have had2 (j : ℕ) (hj : 2 ≤ j) : ((LieAlgebra.ad K L fβ) ^ j) (h : L) = 0 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [add_comm, pow_add, mul_apply_eq_comp, pow_two, mul_apply_eq_comp, had1, map_smul,
        LieAlgebra.ad_apply, lie_self, smul_zero, map_zero]
    rw [twistAct_mk, twistNum_def]
    have hsum :
        ∑ j ∈ Finset.range (N + 1),
          (normAscPoch F j).eval (t + (0 : ℕ)) •
            (T ^ (N - j)) ⁅((LieAlgebra.ad K L fβ) ^ j) (h : L), deformedVermaGenerator b F ν⁆ =
        (ν h + t * algebraMap K F ((IsKilling.rootSystem H).root iβ h)) •
          (T ^ N) (deformedVermaGenerator b F ν) := by
      have hsub :
          ∑ j ∈ Finset.range (N + 1),
            (normAscPoch F j).eval (t + (0 : ℕ)) •
              (T ^ (N - j)) ⁅((LieAlgebra.ad K L fβ) ^ j) (h : L), deformedVermaGenerator b F ν⁆ =
          ∑ j ∈ Finset.range 2,
            (normAscPoch F j).eval (t + (0 : ℕ)) •
              (T ^ (N - j)) ⁅((LieAlgebra.ad K L fβ) ^ j) (h : L),
                deformedVermaGenerator b F ν⁆ := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_).symm
        have hj2 : 2 ≤ j := by simp only [Finset.mem_range, not_lt] at hj; exact hj
        rw [had2 j hj2, zero_lie, map_zero, smul_zero]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, add_zero, normAscPoch_zero, normAscPoch_one,
        Polynomial.eval_one, Polynomial.eval_X, one_smul, pow_zero, pow_one,
        one_apply_eq_self, Nat.sub_zero, lie_deformedVermaGenerator_eq_smul, map_smul,
        had1, smul_lie]
      rw [← algebraMap_smul F (((IsKilling.rootSystem H).root iβ) h), map_smul, ← hTdef]
      have hTN : (T ^ (N - 1)) (T (deformedVermaGenerator b F ν)) =
          (T ^ N) (deformedVermaGenerator b F ν) := by
        rw [← mul_apply_eq_comp, ← pow_succ, show N - 1 + 1 = N by omega]
      rw [hTN, smul_smul, ← add_smul]
    rw [hsum, ← LocMod.smul_mk, LocMod.mk_pow_add]
  · let ann : LieSubalgebra K L :=
      { carrier := {x : L | twistAct (K := K) hFsmul fβ T hTdef hT N hN t x v₀ = 0}
        add_mem' := fun ha hb ↦ by
          change twistAct (K := K) hFsmul fβ T hTdef hT N hN t _ v₀ = 0
          rw [twistAct_add_lie, ha, hb, add_zero]
        zero_mem' := by
          change twistAct (K := K) hFsmul fβ T hTdef hT N hN t 0 v₀ = 0
          rw [← zero_smul K (0 : L), twistAct_smul_lie, map_zero, zero_smul]
        smul_mem' := fun c _ ha ↦ by
          change twistAct (K := K) hFsmul fβ T hTdef hT N hN t _ v₀ = 0
          rw [twistAct_smul_lie, ha, smul_zero]
        lie_mem' := fun {x y} hx hy ↦ by
          change twistAct (K := K) hFsmul fβ T hTdef hT N hN t ⁅x, y⁆ v₀ = 0
          rw [twistAct_lie, hx, hy, map_zero, map_zero, sub_self] }
    suffices hle : positiveNilradical H b ≤ ann from fun x hx ↦ hle hx
    rw [hpos_eq, LieSubalgebra.lieSpan_le, Set.range_subset_iff]
    intro j
    change twistAct (K := K) hFsmul fβ T hTdef hT N hN t (BL.e j) v₀ = 0
    rw [twistAct_mk, twistNum_def]
    by_cases hj : j = iβ
    · rw [hj]
      have had1 : LieAlgebra.ad K L fβ (BL.e iβ) = -BL.h iβ := by
        rw [LieAlgebra.ad_apply, ← lie_skew, (BL.sl2 iβ).lie_e_f]
      have had2 : ((LieAlgebra.ad K L fβ) ^ 2) (BL.e iβ) = (-2 : K) • fβ := by
        rw [pow_two, mul_apply_eq_comp, had1, map_neg, LieAlgebra.ad_apply, ← lie_skew,
          (BL.sl2 iβ).lie_h_f_nsmul, neg_neg, show (-2 : K) • fβ = -(2 • fβ) by
            rw [neg_smul, two_smul, two_smul]]
      have had3 (k : ℕ) (hk : 3 ≤ k) : ((LieAlgebra.ad K L fβ) ^ k) (BL.e iβ) = 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [add_comm, pow_add, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, had2, map_smul,
          LieAlgebra.ad_apply, lie_self, smul_zero, map_zero]
      have hsub :
          ∑ k ∈ Finset.range (N + 1),
            (normAscPoch F k).eval (t + (0 : ℕ)) •
              (T ^ (N - k)) ⁅((LieAlgebra.ad K L fβ) ^ k) (BL.e iβ),
                deformedVermaGenerator b F ν⁆ =
          ∑ k ∈ Finset.range 3,
            (normAscPoch F k).eval (t + (0 : ℕ)) •
              (T ^ (N - k)) ⁅((LieAlgebra.ad K L fβ) ^ k) (BL.e iβ),
                deformedVermaGenerator b F ν⁆ := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_).symm
        have hk3 : 3 ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
        rw [had3 k hk3, zero_lie, map_zero, smul_zero]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have he0 : ⁅BL.e iβ, deformedVermaGenerator b F ν⁆ = 0 :=
        lie_deformedVermaGenerator_eq_zero_of_mem_positiveNilradical b F ν (he_mem iβ)
      have hh0 : ⁅-BL.h iβ, deformedVermaGenerator b F ν⁆ =
          -(ν ((IsKilling.rootSystem H).coroot iβ)) • deformedVermaGenerator b F ν := by
        rw [neg_lie, hh_eq, lie_deformedVermaGenerator_eq_smul, neg_smul]
      have hT12 : (T ^ (N - 2)) (T (deformedVermaGenerator b F ν)) =
          (T ^ (N - 1)) (deformedVermaGenerator b F ν) := by
        rw [← mul_apply_eq_comp, ← pow_succ, show N - 2 + 1 = N - 1 by omega]
      have h0_sum :
          (normAscPoch F 0).eval (t + (0 : ℕ)) •
              (T ^ (N - 0)) ⁅((LieAlgebra.ad K L fβ) ^ 0) (BL.e iβ),
                deformedVermaGenerator b F ν⁆ +
          (normAscPoch F 1).eval (t + (0 : ℕ)) •
              (T ^ (N - 1)) ⁅((LieAlgebra.ad K L fβ) ^ 1) (BL.e iβ),
                deformedVermaGenerator b F ν⁆ +
          (normAscPoch F 2).eval (t + (0 : ℕ)) •
              (T ^ (N - 2)) ⁅((LieAlgebra.ad K L fβ) ^ 2) (BL.e iβ),
                deformedVermaGenerator b F ν⁆ = 0 := by
        simp only [Nat.cast_zero, add_zero, pow_zero, pow_one, one_apply_eq_self, he0, map_zero,
          smul_zero, zero_add, normAscPoch_one, normAscPoch_two, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
          had1, hh0, had2, smul_lie]
        rw [← algebraMap_smul F (-2 : K), map_smul, map_smul, ← hTdef, hT12, smul_smul,
          smul_smul, ← add_smul]
        have hcoeff : t * -ν ((IsKilling.rootSystem H).coroot iβ) +
            (2 : F)⁻¹ * (t * (t + 1)) * algebraMap K F (-2 : K) = 0 := by
          have h2 : (2 : F) ≠ 0 := two_ne_zero
          have hmap : algebraMap K F (-2 : K) = -(2 : F) := by rw [map_neg, map_ofNat]
          rw [hmap]
          have h2inv : (2 : F)⁻¹ * -(2 : F) = -1 := by rw [mul_neg, inv_mul_cancel₀ h2]
          calc t * -ν ((IsKilling.rootSystem H).coroot iβ) +
                (2 : F)⁻¹ * (t * (t + 1)) * -(2 : F)
              = t * -ν ((IsKilling.rootSystem H).coroot iβ) +
                ((2 : F)⁻¹ * -(2 : F)) * (t * (t + 1)) := by ring
            _ = -t * (ν ((IsKilling.rootSystem H).coroot iβ) + t + 1) := by rw [h2inv]; ring
            _ = 0 := by rw [ht, mul_zero]
        rw [hcoeff, zero_smul]
      rw [h0_sum, LocMod.mk_zero]
    · have hcomm : LieAlgebra.ad K L fβ (BL.e j) = 0 := by
        rw [LieAlgebra.ad_apply, ← lie_skew, BL.lie_e_f_ne j iβ hj, neg_zero]
      have h0 : ∑ k ∈ Finset.range (N + 1),
            (normAscPoch F k).eval (t + (0 : ℕ)) •
              (T ^ (N - k)) ⁅((LieAlgebra.ad K L fβ) ^ k) (BL.e j),
                deformedVermaGenerator b F ν⁆ = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        cases k with
        | zero =>
          simp [lie_deformedVermaGenerator_eq_zero_of_mem_positiveNilradical b F ν (he_mem j)]
        | succ k =>
          rw [pow_succ, mul_apply_eq_comp, hcomm, map_zero, zero_lie, map_zero, smul_zero]
      rw [h0, LocMod.mk_zero]

end SimpleRootSingular

/-! ### 2. Twisted Hyperplane Weights and Codimension-1 Verma Embeddings -/

section HyperplaneEmbedding

variable {K : Type} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

/-- The `g`-twisted hyperplane weight `H →ₗ[K] L_α`:
`h ↦ hyperplaneQuotMap B α (C (η h) + toMvPowerSeries B (ι (weylCorootRep H g h)))`. -/
private noncomputable def twistedHyperplaneWeight
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root)
    (g : (IsKilling.rootSystem H).weylGroup) (η : Dual K H) :
    H →ₗ[K] HyperplaneField B α :=
  (Algebra.linearMap K (HyperplaneField B α)).comp η +
    (hyperplaneQuotMap B α).toLinearMap.comp
      ((toMvPowerSeries B).toLinearMap.comp
        ((SymmetricAlgebra.ι K H).comp (weylCorootRep H g)))

private lemma twistedHyperplaneWeight_apply (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) (g : (IsKilling.rootSystem H).weylGroup) (η : Dual K H) (h : H) :
    twistedHyperplaneWeight B α g η h =
      hyperplaneQuotMap B α
        (MvPowerSeries.C (η h) +
          toMvPowerSeries B (SymmetricAlgebra.ι K H (weylCorootRep H g h))) := by
  simp only [twistedHyperplaneWeight, LinearMap.add_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply, AlgHom.toLinearMap_apply, map_add]
  congr 1
  rw [show MvPowerSeries.C (η h) =
      algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K) (η h) by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
    AlgHom.commutes]

private lemma twistedHyperplaneWeight_one (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) (η : Dual K H) :
    twistedHyperplaneWeight B α 1 η = hyperplaneWeight B α η := by
  ext h
  rw [twistedHyperplaneWeight_apply, map_one, one_apply_eq_self, hyperplaneWeight_apply,
    formalWeight_apply, map_add]

/-- `weylCorootRep H g` maps `coroot γ` to `coroot (g γ)`. -/
theorem weylCorootRep_coroot (g : (IsKilling.rootSystem H).weylGroup) (γ : H.root) :
    weylCorootRep H g ((IsKilling.rootSystem H).coroot γ) =
      (IsKilling.rootSystem H).coroot ((IsKilling.rootSystem H).weylGroupToPerm g γ) := by
  refine (IsKilling.cartanEquivDual H).injective (LinearMap.ext fun h : H ↦ ?_)
  let y : Dual K H := IsKilling.cartanEquivDual H h
  have hsymm (a : H) : (IsKilling.cartanEquivDual H a) h = y a := by
    rw [← (IsKilling.cartanEquivDual H).symm_apply_apply h, ← invForm_apply_apply,
      (invForm_isSymm (H := H)).eq, invForm_apply_apply,
      (IsKilling.cartanEquivDual H).symm_apply_apply]
  rw [hsymm, hsymm]
  have h1 := lift_weylAct (H := H) g y (SymmetricAlgebra.ι K H ((IsKilling.rootSystem H).coroot γ))
  rw [weylAct_ι, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply] at h1
  rw [h1]
  have h3 := invForm_coroot_weight (H := H) (g⁻¹ • y) (γ : Weight K H L)
  have h4 := invForm_coroot_weight (H := H) y
    (((IsKilling.rootSystem H).weylGroupToPerm g γ : H.root) : Weight K H L)
  rw [← IsKilling.rootSystem_coroot_apply, ← IsKilling.rootSystem_root_apply] at h3 h4
  have hroot : g • (IsKilling.rootSystem H).root γ =
      (IsKilling.rootSystem H).root ((IsKilling.rootSystem H).weylGroupToPerm g γ) :=
    (IsKilling.rootSystem H).weylGroup_apply_root g γ
  have hlen : invForm ((IsKilling.rootSystem H).root ((IsKilling.rootSystem H).weylGroupToPerm g γ))
        ((IsKilling.rootSystem H).root ((IsKilling.rootSystem H).weylGroupToPerm g γ)) =
      invForm ((IsKilling.rootSystem H).root γ) ((IsKilling.rootSystem H).root γ) := by
    rw [← hroot, invForm_weylGroup_smul_left, inv_smul_smul]
  have hpair : invForm (g⁻¹ • y) ((IsKilling.rootSystem H).root γ) =
      invForm y ((IsKilling.rootSystem H).root ((IsKilling.rootSystem H).weylGroupToPerm g γ)) := by
    rw [invForm_weylGroup_smul_left, inv_inv, hroot]
  have hnorm : invForm ((IsKilling.rootSystem H).root γ) ((IsKilling.rootSystem H).root γ) ≠ 0 := by
    rw [IsKilling.rootSystem_root_apply]
    exact invForm_self_ne_zero (H.isNonZero_coe_root γ)
  rw [hlen] at h4; rw [hpair] at h3
  exact mul_right_cancel₀ hnorm (h3.trans h4.symm)

/-- Casimir classification of singular vectors for `twistedHyperplaneWeight B α g η`. -/
private lemma eq_smul_root_of_singular_twistedHyperplaneWeight (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root)
    (g : (IsKilling.rootSystem H).weylGroup) (η : Dual K H)
    {γ : Dual K H} (hγ0 : γ ≠ 0)
    {v : DeformedVerma b (HyperplaneField B α) (twistedHyperplaneWeight B α g η)} (hv : v ≠ 0)
    (hwt : ∀ h : H, ⁅(h : L), v⁆ =
      (twistedHyperplaneWeight B α g η h - algebraMap K (HyperplaneField B α) (γ h)) • v)
    (hpos : ∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) :
    let α' := (IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α
    γ = (η + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot α') •
      (IsKilling.rootSystem H).root α' := by
  intro α'
  have hcas := casimir_eq_zero_of_singular_vector b hv hwt hpos
  let fRhat : MvPowerSeries (Fin (Module.finrank K H)) K :=
    (2 : MvPowerSeries (Fin (Module.finrank K H)) K) *
      (MvPowerSeries.C (η ((IsKilling.cartanEquivDual H).symm γ)) +
        toMvPowerSeries B (SymmetricAlgebra.ι K H
          (weylCorootRep H g ((IsKilling.cartanEquivDual H).symm γ)))) +
    algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K)
      (invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b - γ) γ)
  have hrhat_div : formalCoroot B α ∣ fRhat := by
    rw [← hyperplaneQuotMap_eq_zero_iff]
    simpa only [fRhat, map_add, map_mul, map_ofNat, AlgHom.commutes,
      twistedHyperplaneWeight_apply] using hcas
  obtain ⟨c₀, hc₀⟩ := exists_smul_coroot_of_formalCoroot_dvd B α hrhat_div
  have hdeg : rhatDeg1 B fRhat =
      (2 : K) • weylCorootRep H g ((IsKilling.cartanEquivDual H).symm γ) := by
    have h2C : (2 : MvPowerSeries (Fin (Module.finrank K H)) K) = algebraMap K _ (2 : K) := by
      rw [map_ofNat]
    simp only [fRhat]
    rw [mul_add, map_add, map_add, h2C, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
      map_smul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      rhatDeg1_C, rhatDeg1_C, smul_zero, zero_add, add_zero, rhatDeg1_toMvPowerSeries_ι]
  rw [hdeg] at hc₀
  have hcor_g : (2 : K) • (IsKilling.cartanEquivDual H).symm γ =
      c₀ • (IsKilling.rootSystem H).coroot α' := by
    have h1 := congrArg (weylCorootRep H g⁻¹) hc₀
    rw [map_smul, map_smul, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self, weylCorootRep_coroot] at h1
    exact h1
  have hγ_mult : ∃ d : K, γ = d • (IsKilling.rootSystem H).root α' := by
    have h1 := congrArg (IsKilling.cartanEquivDual H) hcor_g
    rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, IsKilling.rootSystem_coroot_apply,
      cartanEquivDual_coroot, ← IsKilling.rootSystem_root_apply, smul_smul] at h1
    refine ⟨(2 : K)⁻¹ * (c₀ * (2 * (invForm ((IsKilling.rootSystem H).root α')
      ((IsKilling.rootSystem H).root α'))⁻¹)), ?_⟩
    have h2 := congrArg ((2 : K)⁻¹ • ·) h1
    simpa [smul_smul] using h2
  obtain ⟨d, rfl⟩ := hγ_mult
  have hd0 : d ≠ 0 := fun hz ↦ hγ0 (by rw [hz, zero_smul])
  have hcc : (2 : K) * η ((IsKilling.cartanEquivDual H).symm
        (d • (IsKilling.rootSystem H).root α')) +
      invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b -
        d • (IsKilling.rootSystem H).root α') (d • (IsKilling.rootSystem H).root α') = 0 := by
    obtain ⟨q, hq⟩ := hrhat_div
    have h1 := congrArg MvPowerSeries.constantCoeff hq
    simp only [fRhat, map_add, map_mul, map_ofNat, constantCoeff_formalCoroot, zero_mul,
      MvPowerSeries.constantCoeff_C, constantCoeff_toMvPowerSeries,
      SymmetricAlgebra.algebraMapInv_ι, add_zero, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  have hnorm : invForm ((IsKilling.rootSystem H).root α')
      ((IsKilling.rootSystem H).root α') ≠ 0 := by
    rw [IsKilling.rootSystem_root_apply]
    exact invForm_self_ne_zero (H.isNonZero_coe_root α')
  have hη_inv : η ((IsKilling.cartanEquivDual H).symm
      (d • (IsKilling.rootSystem H).root α')) =
      d * invForm η ((IsKilling.rootSystem H).root α') := by
    rw [← invForm_apply_apply, map_smul, smul_eq_mul]
  rw [hη_inv] at hcc
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hcc
  have h2inv : 2 * invForm (η + weylVector (IsKilling.rootSystem H) b)
        ((IsKilling.rootSystem H).root α') =
      (η + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot α') *
        invForm ((IsKilling.rootSystem H).root α') ((IsKilling.rootSystem H).root α') := by
    have h1 := invForm_coroot_weight (H := H)
      (η + weylVector (IsKilling.rootSystem H) b) (α' : Weight K H L)
    rw [← IsKilling.rootSystem_coroot_apply, ← IsKilling.rootSystem_root_apply] at h1
    exact h1.symm
  have hfactor : d * ((η + weylVector (IsKilling.rootSystem H) b)
        ((IsKilling.rootSystem H).coroot α') - d) *
      invForm ((IsKilling.rootSystem H).root α') ((IsKilling.rootSystem H).root α') = 0 := by
    have hadd : invForm (η + weylVector (IsKilling.rootSystem H) b)
          ((IsKilling.rootSystem H).root α') =
        invForm η ((IsKilling.rootSystem H).root α') +
          invForm (weylVector (IsKilling.rootSystem H) b)
            ((IsKilling.rootSystem H).root α') := by
      simp
    linear_combination hcc - d * h2inv + 2 * d * hadd
  have hd_eq : d = (η + weylVector (IsKilling.rootSystem H) b)
      ((IsKilling.rootSystem H).coroot α') :=
    (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hnorm)).resolve_left
      hd0)).symm
  rw [hd_eq]

/-- For a positive root `β ≠ g⁻¹(α)`, the value `twistedHyperplaneWeight B α g η (coroot β)` is
not in the image of `algebraMap K L_α`. -/
private lemma twistedHyperplaneWeight_coroot_notMem_range_K (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {α β : H.root}
    (g : (IsKilling.rootSystem H).weylGroup) (η : Dual K H)
    (hα' : (IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α ∈ posRoots (IsKilling.rootSystem H) b)
    (hβ : β ∈ posRoots (IsKilling.rootSystem H) b)
    (hne : β ≠ (IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α)
    (c : K) :
    twistedHyperplaneWeight B α g η ((IsKilling.rootSystem H).coroot β) ≠
      algebraMap K (HyperplaneField B α) c := by
  intro heq
  rw [twistedHyperplaneWeight_apply] at heq
  have hc_eq : algebraMap K (HyperplaneField B α) c =
      hyperplaneQuotMap B α (MvPowerSeries.C c) := by
    rw [show MvPowerSeries.C c = algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K) c by
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
      AlgHom.commutes]
  rw [hc_eq, ← sub_eq_zero, ← map_sub, hyperplaneQuotMap_eq_zero_iff] at heq
  obtain ⟨d, hd⟩ := exists_smul_coroot_of_formalCoroot_dvd B α heq
  rw [map_sub, map_add, rhatDeg1_C, rhatDeg1_C, zero_add, sub_zero,
    rhatDeg1_toMvPowerSeries_ι] at hd
  have h1 := congrArg (weylCorootRep H g⁻¹) hd
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_smul,
    weylCorootRep_coroot] at h1
  have hd0 : d ≠ 0 := fun h0 ↦
    coroot_ne_zero β (by rw [h1, h0, zero_smul])
  have h2 : (IsKilling.rootSystem H).coroot ((IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α) =
      d⁻¹ • (IsKilling.rootSystem H).coroot β := by
    rw [h1, inv_smul_smul₀ hd0]
  exact coroot_not_smul_of_ne_posRoots b
    ((mem_posRootsFinset (IsKilling.rootSystem H) b β).mpr hβ)
    ((mem_posRootsFinset (IsKilling.rootSystem H) b _).mpr hα') hne d⁻¹ h2

/-- An injective `L`-equivariant map `ι₁ : M(μ) → Θ_f(t)(M(μ')[f⁻¹])` sending the generator
of `M(μ)` to `mk (gen μ') 0` extends to an `L`-equivariant bijection
`Φ : M(μ)[f⁻¹] ≃ Θ_f(t)(M(μ')[f⁻¹])`. -/
private lemma locMod_extend_bijective_of_twistAct (b : (IsKilling.rootSystem H).Base)
    (F : Type u) [Field F] [CharZero F] [Algebra K F] (μ μ' : H →ₗ[K] F)
    (f : L) (T₁ : Module.End F (DeformedVerma b F μ)) (hT₁def : ∀ v, T₁ v = ⁅f, v⁆)
    (hT₁ : Function.Injective T₁)
    (T₂ : Module.End F (DeformedVerma b F μ')) (hT₂def : ∀ v, T₂ v = ⁅f, v⁆)
    (hT₂ : Function.Injective T₂)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0) (t : F)
    (ι₁ : DeformedVerma b F μ →ₗ[F] LocMod T₂ hT₂)
    (hι₁_inj : Function.Injective ι₁)
    (hι₁_gen : ι₁ (deformedVermaGenerator b F μ) =
      LocMod.mk (hT := hT₂) (deformedVermaGenerator b F μ') 0)
    (hι₁_L : ∀ (x : L) (u : DeformedVerma b F μ),
      ι₁ ⁅x, u⁆ = twistAct (K := K) (lie_smul_deformedVerma b F μ') f T₂ hT₂def hT₂ N hN t
        x (ι₁ u)) :
    have hι₁_T : ∀ u, ι₁ (T₁ u) = LocMod.shift hT₂ (ι₁ u) := fun u ↦ by
      rw [hT₁def, hι₁_L, twistAct_f]
    let Φ := LocMod.extend hT₁ hT₂ ι₁ hι₁_T
    Function.Injective Φ ∧ Function.Surjective Φ ∧
      ∀ (x : L) (v : LocMod T₁ hT₁),
        Φ (twistAct (K := K) (lie_smul_deformedVerma b F μ) f T₁ hT₁def hT₁ N hN 0 x v) =
          twistAct (K := K) (lie_smul_deformedVerma b F μ') f T₂ hT₂def hT₂ N hN t x (Φ v) := by
  intro hι₁_T Φ
  have hΦ_inj : Function.Injective Φ := LocMod.extend_injective _ _ _ _ hι₁_inj
  have hΦ_L : ∀ (k d : ℕ) (x : L), ((LieAlgebra.ad K L f) ^ d) x = 0 →
      ∀ u : DeformedVerma b F μ,
        Φ (twistAct (K := K) (lie_smul_deformedVerma b F μ) f T₁ hT₁def hT₁ N hN 0 x
            (LocMod.mk (hT := hT₁) u k)) =
          twistAct (K := K) (lie_smul_deformedVerma b F μ') f T₂ hT₂def hT₂ N hN t x
            (Φ (LocMod.mk (hT := hT₁) u k)) := by
    intro k
    induction k with
    | zero =>
      intro _ x _ u
      rw [twistAct_zero_mk_zero, LocMod.extend_mk, LocMod.extend_mk, pow_zero,
        one_apply_eq_self, one_apply_eq_self]
      exact hι₁_L x u
    | succ k ihk =>
      intro d
      induction d with
      | zero =>
        intro x hx u
        have hx0 : x = 0 := by simpa using hx
        subst hx0
        have h0 {ν : H →ₗ[K] F} {T : Module.End F (DeformedVerma b F ν)}
            (hTd : ∀ v, T v = ⁅f, v⁆) (hTi : Function.Injective T) (z : F) (v : LocMod T hTi) :
            twistAct (K := K) (lie_smul_deformedVerma b F ν) f T hTd hTi N hN z 0 v = 0 := by
          rw [← zero_smul K (0 : L), twistAct_smul_lie, map_zero, zero_smul]
        rw [h0, h0, map_zero]
      | succ d ihd =>
        intro x hx u
        apply LocMod.shift_injective hT₂
        have hcomm {ν : H →ₗ[K] F} {T : Module.End F (DeformedVerma b F ν)}
            (hTd : ∀ v, T v = ⁅f, v⁆) (hTi : Function.Injective T) (z : F) (v : LocMod T hTi) :
            LocMod.shift hTi
              (twistAct (K := K) (lie_smul_deformedVerma b F ν) f T hTd hTi N hN z x v) =
            twistAct (K := K) (lie_smul_deformedVerma b F ν) f T hTd hTi N hN z x
              (LocMod.shift hTi v) +
            twistAct (K := K) (lie_smul_deformedVerma b F ν) f T hTd hTi N hN z
              (LieAlgebra.ad K L f x) v := by
          rw [← twistAct_f (lie_smul_deformedVerma b F ν) f T hTd hTi N hN z,
            ← twistAct_f (lie_smul_deformedVerma b F ν) f T hTd hTi N hN z v,
            LieAlgebra.ad_apply, twistAct_lie]
          abel
        have hsh_step : LocMod.shift hT₁ (LocMod.mk (hT := hT₁) u (k + 1)) =
            LocMod.mk (hT := hT₁) u k := by
          rw [LocMod.shift_mk, LocMod.mk_eq_iff, pow_succ, mul_apply_eq_comp]
        rw [← LocMod.extend_shift, hcomm hT₁def hT₁ 0, hcomm hT₂def hT₂ t, map_add,
          ← LocMod.extend_shift, hsh_step]
        have hx' : ((LieAlgebra.ad K L f) ^ d) (LieAlgebra.ad K L f x) = 0 := by
          rw [← mul_apply_eq_comp, ← pow_succ]; exact hx
        rw [ihk (d + 1) x hx u, ihd (LieAlgebra.ad K L f x) hx' u]
  have hΦ_L_all (x : L) (v : LocMod T₁ hT₁) :
      Φ (twistAct (K := K) (lie_smul_deformedVerma b F μ) f T₁ hT₁def hT₁ N hN 0 x v) =
        twistAct (K := K) (lie_smul_deformedVerma b F μ') f T₂ hT₂def hT₂ N hN t x (Φ v) :=
    Quotient.inductionOn v fun a ↦ hΦ_L a.2 (N + 1) x (hN x) a.1
  have hΦ_surj : Function.Surjective Φ := by
    let R_im := LinearMap.range Φ
    have hR_inv : ∀ w ∈ R_im, LocMod.invShift hT₂ w ∈ R_im := by
      rintro _ ⟨v, rfl⟩; exact ⟨LocMod.invShift hT₁ v, LocMod.extend_invShift _ _ _ _ v⟩
    have hR_invpow : ∀ (j : ℕ) w, w ∈ R_im → ((LocMod.invShift hT₂) ^ j) w ∈ R_im := by
      intro j; induction j with
      | zero => intro w hw; exact hw
      | succ j ihj =>
        intro w hw; rw [pow_succ', mul_apply_eq_comp]; exact hR_inv _ (ihj w hw)
    have hR_twist : ∀ (x : L) w, w ∈ R_im →
        twistAct (K := K) (lie_smul_deformedVerma b F μ') f T₂ hT₂def hT₂ N hN t x w ∈ R_im := by
      rintro x _ ⟨v, rfl⟩
      exact ⟨twistAct (K := K) (lie_smul_deformedVerma b F μ) f T₁ hT₁def hT₁ N hN 0 x v,
        hΦ_L_all x v⟩
    have hR_untwist (x : L) (w : LocMod T₂ hT₂) (hw : w ∈ R_im) :
        twistAct (K := K) (lie_smul_deformedVerma b F μ') f T₂ hT₂def hT₂ N hN 0 x w ∈ R_im := by
      have hrev := twistAct_add_param (K := K) (lie_smul_deformedVerma b F μ') f T₂ hT₂def hT₂
        N hN t (-t) x w
      rw [add_neg_cancel] at hrev
      rw [hrev]
      exact sum_mem fun j _ ↦ R_im.smul_mem _ (hR_invpow j _ (hR_twist _ w hw))
    let A : Subalgebra K U :=
      { carrier := {u | ∀ m : DeformedVerma b F μ',
          LocMod.mk (hT := hT₂) m 0 ∈ R_im →
          LocMod.mk (hT := hT₂) (((1 : F) ⊗ₜ[K] u) • m) 0 ∈ R_im}
        mul_mem' := fun {u₁ u₂} h₁ h₂ m hm ↦ by
          have hmul : ((1 : F) ⊗ₜ[K] (u₁ * u₂)) • m =
              ((1 : F) ⊗ₜ[K] u₁) • (((1 : F) ⊗ₜ[K] u₂) • m) := by
            rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [hmul]; exact h₁ _ (h₂ m hm)
        one_mem' := fun m hm ↦ by
          change LocMod.mk (hT := hT₂) ((1 : F ⊗[K] U) • m) 0 ∈ R_im
          rwa [one_smul]
        add_mem' := fun {u₁ u₂} h₁ h₂ m hm ↦ by
          rw [TensorProduct.tmul_add, add_smul, ← LocMod.mk_add_same]
          exact R_im.add_mem (h₁ m hm) (h₂ m hm)
        zero_mem' := fun m _ ↦ by
          rw [TensorProduct.tmul_zero, zero_smul, LocMod.mk_zero]; exact R_im.zero_mem
        algebraMap_mem' := fun c m hm ↦ by
          have hsc : ((1 : F) ⊗ₜ[K] algebraMap K U c) • m = algebraMap K F c • m := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, smul_assoc,
              show ((1 : F) ⊗ₜ[K] (1 : U)) • m = m from one_smul _ m, algebraMap_smul]
          rw [hsc, ← LocMod.smul_mk]; exact R_im.smul_mem _ hm }
    have hA_ι (x : L) : _root_.UniversalEnvelopingAlgebra.ι K x ∈ A := fun m hm ↦ by
      rw [← deformedVerma_lie_def, ← twistAct_zero_mk_zero (lie_smul_deformedVerma b F μ') f
        T₂ hT₂def hT₂ N hN x m]
      exact hR_untwist x _ hm
    have hA_top : A = ⊤ := by
      let _ : LieRing A := LieRing.ofAssociativeRing
      let _ : LieAlgebra K A := LieAlgebra.ofAssociativeAlgebra
      let _ : LieRing U := LieRing.ofAssociativeRing
      let _ : LieAlgebra K U := LieAlgebra.ofAssociativeAlgebra
      let fA : L →ₗ⁅K⁆ A :=
        { toFun := fun x ↦ ⟨_root_.UniversalEnvelopingAlgebra.ι K x, hA_ι x⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x)
          map_lie' := fun {x y} ↦
            Subtype.ext ((_root_.UniversalEnvelopingAlgebra.ι K).map_lie x y) }
      have hid : A.val.comp (_root_.UniversalEnvelopingAlgebra.lift K fA) = AlgHom.id K U := by
        apply _root_.UniversalEnvelopingAlgebra.hom_ext
        ext x
        change A.val (_root_.UniversalEnvelopingAlgebra.lift K fA
          (_root_.UniversalEnvelopingAlgebra.ι K x)) = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      rw [eq_top_iff]; intro u _
      have hu : ((_root_.UniversalEnvelopingAlgebra.lift K fA) u).1 = u := AlgHom.congr_fun hid u
      rw [← hu]; exact (_root_.UniversalEnvelopingAlgebra.lift K fA u).2
    let S_sub : Submodule (F ⊗[K] U) (DeformedVerma b F μ') :=
      { carrier := {m | LocMod.mk (hT := hT₂) m 0 ∈ R_im}
        add_mem' := fun {m₁ m₂} h₁ h₂ ↦ by
          change LocMod.mk (hT := hT₂) (m₁ + m₂) 0 ∈ R_im
          rw [← LocMod.mk_add_same]; exact R_im.add_mem h₁ h₂
        zero_mem' := by
          change LocMod.mk (hT := hT₂) 0 0 ∈ R_im
          rw [LocMod.mk_zero]; exact R_im.zero_mem
        smul_mem' := fun r m hm ↦ by
          induction r using TensorProduct.inductionOn with
          | tmul a u =>
            have htmul : (a ⊗ₜ[K] u) • m = a • (((1 : F) ⊗ₜ[K] u) • m) := by
              rw [← algebraMap_smul (F ⊗[K] U) a, smul_smul,
                Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
                mul_one, one_mul]; rfl
            change LocMod.mk (hT := hT₂) _ 0 ∈ R_im
            rw [htmul, ← LocMod.smul_mk]
            have huA : u ∈ A := by rw [hA_top]; exact Algebra.mem_top
            exact R_im.smul_mem a (huA m hm)
          | add r₁ r₂ ih₁ ih₂ =>
            rw [add_smul]
            change LocMod.mk (hT := hT₂) _ 0 ∈ R_im
            rw [← LocMod.mk_add_same]; exact R_im.add_mem ih₁ ih₂ }
    have hS_top : S_sub = ⊤ := by
      rw [eq_top_iff, ← span_deformedVermaGenerator_eq_top b F μ',
        Submodule.span_singleton_le_iff_mem]
      exact ⟨LocMod.mk (hT := hT₁) (deformedVermaGenerator b F μ) 0, by
        rw [LocMod.extend_mk, pow_zero, one_apply_eq_self]; exact hι₁_gen⟩
    intro w
    refine Quotient.inductionOn w fun a ↦ ?_
    have hm : LocMod.mk (hT := hT₂) a.1 0 ∈ R_im := by
      change a.1 ∈ S_sub; rw [hS_top]; exact Submodule.mem_top
    have := hR_invpow a.2 _ hm
    rwa [LocMod.invShift_pow_mk, zero_add] at this
  exact ⟨hΦ_inj, hΦ_surj, hΦ_L_all⟩

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L] in
/-- **Minimal-denominator descent**: in `M[f⁻¹]`, if `w₀` is annihilated by `e` and has `h`-weight
`cβ ∉ ℕ` for an `sl₂`-triple `(h, e, f)`, then `w₀` already lies in `M` (`kmin = 0`). -/
private lemma exists_mk_zero_of_singular_locMod {F : Type u} [Field F] [CharZero F] [Algebra K F]
    {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
    [LieRingModule L M] [LieModule K L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    {h e f : L} (hsl2 : IsSl2Triple h e f)
    (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (w₀ : LocMod T hT) (cβ : F) (hcβ_ne : ∀ k' : ℕ, cβ ≠ (k' : F))
    (hw₀_h : twistAct (K := K) hFsmul f T hTdef hT N hN 0 h w₀ = cβ • w₀)
    (hw₀_e : twistAct (K := K) hFsmul f T hTdef hT N hN 0 e w₀ = 0) :
    ∃ u : M, w₀ = LocMod.mk (hT := hT) u 0 := by
  have hex_k : ∃ k : ℕ, ∃ u : M, w₀ = LocMod.mk (hT := hT) u k :=
    Quotient.inductionOn w₀ fun a ↦ ⟨a.2, a.1, rfl⟩
  classical
  let kmin := Nat.find hex_k
  obtain ⟨u, hu_eq⟩ := Nat.find_spec hex_k
  change w₀ = LocMod.mk (hT := hT) u kmin at hu_eq
  have hkmin0 : kmin = 0 := by
    by_contra hk_ne
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    let _ : Module K (TwistedLoc T hT 0) :=
      Module.compHom (LocMod T hT) (algebraMap K F)
    let _ : IsScalarTower K F (TwistedLoc T hT 0) :=
      ⟨fun c a v ↦ by rw [Algebra.smul_def]; exact mul_smul (algebraMap K F c) a v⟩
    let _ : LieRingModule L (TwistedLoc T hT 0) :=
      { bracket := fun x v ↦ twistAct (K := K) hFsmul f T hTdef hT N hN 0 x v
        add_lie := fun x y v ↦ twistAct_add_lie _ _ _ _ _ _ _ _ x y v
        lie_add := fun x v₁ v₂ ↦ map_add _ v₁ v₂
        leibniz_lie := fun x y v ↦ by rw [twistAct_lie]; abel }
    let _ : LieModule K L (TwistedLoc T hT 0) :=
      { smul_lie := fun c x v ↦ twistAct_smul_lie _ _ _ _ _ _ _ _ c x v
        lie_smul := fun c x v ↦ by
          change twistAct _ _ _ _ _ _ _ _ x (algebraMap K F c • v) =
            algebraMap K F c • twistAct _ _ _ _ _ _ _ _ x v
          rw [map_smul] }
    have hsl2_loc := (sl2_e_f_pow (F := F) (M := TwistedLoc T hT 0)
      (fun a x v ↦ map_smul _ a v) hsl2 (hv := hw₀_h)).2 k'
    have hTloc_eq :
        ({ toFun := fun v : TwistedLoc T hT 0 ↦ ⁅f, v⁆
           map_add' := fun v₁ v₂ ↦ lie_add f v₁ v₂
           map_smul' := fun a v ↦ map_smul _ a v } : Module.End F (TwistedLoc T hT 0)) =
        LocMod.shift hT :=
      LinearMap.ext fun v ↦ twistAct_f _ _ _ _ _ _ _ _ v
    rw [hTloc_eq, show ⁅e, (w₀ : TwistedLoc T hT 0)⁆ = 0 from hw₀_e, map_zero, zero_add] at hsl2_loc
    have hsh_k : ((LocMod.shift hT) ^ (k' + 1)) w₀ = LocMod.mk (hT := hT) u 0 := by
      rw [hu_eq, hk', LocMod.shift_pow_mk, show k'.succ = 0 + (k' + 1) by omega]
      exact LocMod.mk_pow_add (hT := hT) u 0 (k' + 1)
    have hsh_k' : ((LocMod.shift hT) ^ k') w₀ = LocMod.mk (hT := hT) u 1 := by
      rw [hu_eq, hk', LocMod.shift_pow_mk, show k'.succ = 1 + k' by omega]
      exact LocMod.mk_pow_add (hT := hT) u 1 k'
    have hLHS : ⁅e, (LocMod.mk (hT := hT) u 0 : TwistedLoc T hT 0)⁆ =
        LocMod.mk (hT := hT) ⁅e, u⁆ 0 :=
      twistAct_zero_mk_zero hFsmul f T hTdef hT N hN e u
    rw [hsh_k, hsh_k', hLHS] at hsl2_loc
    have hsc_ne : (((k' + 1 : ℕ) : F) * (cβ - (k' : F))) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')) (sub_ne_zero.mpr (hcβ_ne k'))
    let u' : M := ((((k' + 1 : ℕ) : F) * (cβ - (k' : F)))⁻¹) • ⁅e, u⁆
    have hu_eq' : u = T u' := by
      have h1 := congrArg ((((k' + 1 : ℕ) : F) * (cβ - (k' : F)))⁻¹ • ·) hsl2_loc
      rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul, LocMod.smul_mk] at h1
      simpa [u'] using (LocMod.mk_eq_iff.mp h1).symm
    have hless : ∃ u'' : M, w₀ = LocMod.mk (hT := hT) u'' k' := ⟨u', by
      rw [hu_eq, hk', hu_eq']; change LocMod.mk (hT := hT) ((T ^ 1) u') (k' + 1) = _
      exact LocMod.mk_pow_add (hT := hT) u' k' 1⟩
    have hle_find : kmin ≤ k' := Nat.find_min' hex_k hless
    omega
  exact ⟨u, hkmin0 ▸ hu_eq⟩

/-- Every root reflection in the Weyl group is an involution. -/
private lemma weylGroup_ofIdx_inv (β : H.root) :
    (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β)⁻¹ =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β := by
  refine eq_of_forall_smul_dual_eq fun y ↦ ?_
  have hsq : RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β •
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β • y) = y := by
    change (IsKilling.rootSystem H).reflection β ((IsKilling.rootSystem H).reflection β y) = y
    exact Module.involutive_reflection _ y
  have h2 := congrArg ((RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β)⁻¹ • ·) hsq
  rwa [inv_smul_smul, eq_comm] at h2

/-- Relation between `twistedHyperplaneWeight B α (g * s_β)` and `twistedHyperplaneWeight B α g`. -/
private lemma twistedHyperplaneWeight_reflection_rel (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {lam : Dual K H} {α β : H.root}
    (hβ_supp : β ∈ b.support) (g w : (IsKilling.rootSystem H).weylGroup) :
    let sβ := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β
    let μ := twistedHyperplaneWeight B α g (dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam)
    let μ' := twistedHyperplaneWeight B α (g * sβ)
      (dotAction (IsKilling.rootSystem H) b ((g * sβ)⁻¹ * w) lam)
    let t := μ ((IsKilling.rootSystem H).coroot β) + 1
    (∀ h : H, μ' h + t * algebraMap K (HyperplaneField B α) ((IsKilling.rootSystem H).root β h) =
        μ h) ∧
      μ' ((IsKilling.rootSystem H).coroot β) + t + 1 = 0 := by
  intro sβ μ μ' t
  have hrel (h : H) :
      μ' h + t * algebraMap K (HyperplaneField B α) ((IsKilling.rootSystem H).root β h) = μ h := by
    have hcor : weylCorootRep H (g * sβ) h = weylCorootRep H g h -
        ((IsKilling.rootSystem H).root β h) •
          weylCorootRep H g ((IsKilling.rootSystem H).coroot β) := by
      simp only [sβ, map_mul, mul_apply_eq_comp, weylCorootRep_ofIdx,
        RootPairing.coreflection_apply, map_sub, map_smul]; rfl
    have hη : (dotAction (IsKilling.rootSystem H) b ((g * sβ)⁻¹ * w) lam) h =
        (dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam) h -
          ((dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam)
            ((IsKilling.rootSystem H).coroot β) + 1) * (IsKilling.rootSystem H).root β h := by
      let ξ : Dual K H := (g⁻¹ * w) • (lam + weylVector (IsKilling.rootSystem H) b)
      have h1 : (g * sβ)⁻¹ * w = sβ * (g⁻¹ * w) := by
        rw [mul_inv_rev, weylGroup_ofIdx_inv β, mul_assoc]
      have hρβ : (weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot β) = 1 :=
        TauCeti.coroot'_weylVector (IsKilling.rootSystem H) b hβ_supp
      have hξβ : ((IsKilling.rootSystem H).coroot' β) ξ =
          (dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam)
            ((IsKilling.rootSystem H).coroot β) + 1 := by
        rw [dotAction_def, LinearMap.sub_apply, hρβ]
        change ξ ((IsKilling.rootSystem H).coroot β) =
          ξ ((IsKilling.rootSystem H).coroot β) - 1 + 1; ring
      have hrefl : (sβ • ξ) h = ξ h - ((IsKilling.rootSystem H).coroot' β ξ) *
          (IsKilling.rootSystem H).root β h := by
        change ((IsKilling.rootSystem H).reflection β ξ) h = _
        rw [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      nth_rw 1 [h1, dotAction_def, mul_smul]; nth_rw 1 [dotAction_def]
      change (sβ • ξ - weylVector (IsKilling.rootSystem H) b) h =
        (ξ - weylVector (IsKilling.rootSystem H) b) h - _
      rw [LinearMap.sub_apply, LinearMap.sub_apply, hrefl, hξβ]; ring
    have hC (c : K) : hyperplaneQuotMap B α (MvPowerSeries.C c) =
        algebraMap K (HyperplaneField B α) c := by
      rw [show MvPowerSeries.C c = algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K) c by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
        AlgHom.commutes]
    have hCsmul (c : K) (p : MvPowerSeries (Fin (Module.finrank K H)) K) :
        hyperplaneQuotMap B α (c • p) =
          algebraMap K (HyperplaneField B α) c * hyperplaneQuotMap B α p := by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    have hι : toMvPowerSeries B (SymmetricAlgebra.ι K H (weylCorootRep H (g * sβ) h)) =
        toMvPowerSeries B (SymmetricAlgebra.ι K H (weylCorootRep H g h)) -
          ((IsKilling.rootSystem H).root β h) • toMvPowerSeries B
            (SymmetricAlgebra.ι K H (weylCorootRep H g ((IsKilling.rootSystem H).coroot β))) := by
      rw [hcor, map_sub, map_smul, map_sub, map_smul]
    dsimp only [μ', μ, t]
    rw [twistedHyperplaneWeight_apply, twistedHyperplaneWeight_apply, twistedHyperplaneWeight_apply,
      hι, hη, map_add, map_add, map_add, map_sub, map_sub, map_sub, hC, hC, hC, hCsmul,
      map_mul, map_add, map_one]
    ring
  refine ⟨hrel, ?_⟩
  have h1 := hrel ((IsKilling.rootSystem H).coroot β)
  have h2 : (IsKilling.rootSystem H).root β ((IsKilling.rootSystem H).coroot β) = (2 : K) := by
    simpa [RootPairing.pairing] using (IsKilling.rootSystem H).pairing_same β
  rw [h2, map_ofNat] at h1
  have ht_def : t = μ ((IsKilling.rootSystem H).coroot β) + 1 := rfl
  linear_combination h1 - ht_def

/-- Abstract Mathieu-twisting step over any `K`-field `F` of characteristic zero: given a nonzero
singular vector `vIH` of weight `μ' - m • s_β(α')` in `DeformedVerma b F μ'`, constructs a nonzero
singular vector of weight `μ - m • α'` in `DeformedVerma b F μ`. -/
private lemma exists_singular_vector_mathieu_step (b : (IsKilling.rootSystem H).Base)
    (F : Type u) [Field F] [CharZero F] [Algebra K F]
    {α' β : H.root} (hβ_supp : β ∈ b.support)
    (hlt_ht : b.IsPos ((IsKilling.rootSystem H).reflectionPerm β α') ∧
      b.height ((IsKilling.rootSystem H).reflectionPerm β α') < b.height α')
    {m : ℕ} {μ μ' : H →ₗ[K] F}
    (hμ'_rel : ∀ h : H, μ' h + (μ ((IsKilling.rootSystem H).coroot β) + 1) *
      algebraMap K F ((IsKilling.rootSystem H).root β h) = μ h)
    (ht_μ' : μ' ((IsKilling.rootSystem H).coroot β) +
      (μ ((IsKilling.rootSystem H).coroot β) + 1) + 1 = 0)
    (hker_sing : ∀ {γ : Dual K H} {v : DeformedVerma b F μ}, γ ≠ 0 → v ≠ 0 →
      (∀ h : H, ⁅(h : L), v⁆ = (μ h - algebraMap K F (γ h)) • v) →
      (∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) →
      γ = m • (IsKilling.rootSystem H).root α')
    (hcβ_ne : ∀ k' : ℕ, μ ((IsKilling.rootSystem H).coroot β) -
      algebraMap K F ((m • (IsKilling.rootSystem H).root α')
        ((IsKilling.rootSystem H).coroot β)) ≠ (k' : F))
    (vIH : DeformedVerma b F μ') (hvIH_ne : vIH ≠ 0)
    (hvIH_wt : ∀ h : H, ⁅(h : L), vIH⁆ =
      (μ' h - algebraMap K F
        ((m • (IsKilling.rootSystem H).root ((IsKilling.rootSystem H).reflectionPerm β α')) h)) •
        vIH)
    (hvIH_pos : ∀ x ∈ positiveNilradical H b, ⁅x, vIH⁆ = 0) :
    ∃ v : DeformedVerma b F μ, v ≠ 0 ∧
      (∀ h : H, ⁅(h : L), v⁆ =
        (μ h - algebraMap K F ((m • (IsKilling.rootSystem H).root α') h)) • v) ∧
      (∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) := by
  let α'' := (IsKilling.rootSystem H).reflectionPerm β α'
  let ν₂ : H →ₗ[K] F := μ' - (Algebra.linearMap K F).comp (m • (IsKilling.rootSystem H).root α'')
  obtain ⟨ψ, hψ_gen, -⟩ := existsUnique_deformedVermaHom b F ν₂ vIH
    (fun h ↦ by
      rw [← deformedVerma_lie_def]
      change ⁅(h : L), vIH⁆ = algebraMap F (F ⊗[K] U) (ν₂ h) • vIH
      rw [algebraMap_smul]; exact hvIH_wt h)
    (fun x hx ↦ by rw [← deformedVerma_lie_def]; exact hvIH_pos x hx)
  obtain ⟨BL, hh, _, hf, hpos_eq⟩ := exists_basis_with_rootSpaces b
  let iβ : b.support := ⟨β, hβ_supp⟩
  have hf_rs : BL.f iβ ∈ rootSpace H (-((β : Weight K H L) : H → K)) := hf iβ
  have hf_mem : BL.f iβ ∈ negativeNilradical H b :=
    TauCeti.mem_negativeNilradical_of_mem_rootSpace H b
      (TauCeti.neg_mem_negRoots_of_mem_posRoots b
        (TauCeti.support_subset_posRoots (IsKilling.rootSystem H) b hβ_supp))
      (by convert hf_rs using 2; ext h; rw [Weight.toLinear_apply, IsKilling.val_neg_root]; rfl)
  have hf_ne : (⟨BL.f iβ, hf_mem⟩ : negativeNilradical H b) ≠ 0 := fun h0 ↦
    (BL.sl2 iβ).f_ne_zero (congrArg Subtype.val h0)
  obtain ⟨N₀, hN₀⟩ := exists_ad_pow_eq_zero_of_mem_neg_rootSpace β hf_rs
  let N := N₀ + 2
  have hN2 : 2 ≤ N := by omega
  have hN : ∀ y : L, ((LieAlgebra.ad K L (BL.f iβ)) ^ (N + 1)) y = 0 := fun y ↦ by
    rw [show N + 1 = 2 + (N₀ + 1) by omega, pow_add, mul_apply_eq_comp, hN₀ y, map_zero]
  let mkT (ν : H →ₗ[K] F) : Module.End F (DeformedVerma b F ν) :=
    { toFun := fun v ↦ ⁅BL.f iβ, v⁆
      map_add' := fun v₁ v₂ ↦ lie_add (BL.f iβ) v₁ v₂
      map_smul' := fun a v ↦ lie_smul_deformedVerma b F ν a (BL.f iβ) v }
  have hTinj (ν : H →ₗ[K] F) : Function.Injective (mkT ν) :=
    lie_f_injective_deformedVerma b F ν ⟨BL.f iβ, hf_mem⟩ hf_ne
  let t : F := μ ((IsKilling.rootSystem H).coroot β) + 1
  let _ : Module (F ⊗[K] U) (TwistedLoc (mkT μ') (hTinj μ') t) :=
    twistedLocModule (K := K) (lie_smul_deformedVerma b F μ') (BL.f iβ) (mkT μ')
      (fun _ ↦ rfl) (hTinj μ') N hN t
  have hsing_μ' := isSingular_mk_zero_twistAct b F μ' BL hh hf hpos_eq iβ
    (lie_smul_deformedVerma b F μ') (mkT μ') (fun _ ↦ rfl) (hTinj μ') N hN2 hN t ht_μ'
  have hact_eq (x : L) (v : TwistedLoc (mkT μ') (hTinj μ') t) :
      ((1 : F) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) • v =
        twistAct (K := K) (lie_smul_deformedVerma b F μ') (BL.f iβ) (mkT μ') (fun _ ↦ rfl)
          (hTinj μ') N hN t x v :=
    twistedLocModule_tmul_ι (K := K) (lie_smul_deformedVerma b F μ') (BL.f iβ) (mkT μ')
      (fun _ ↦ rfl) (hTinj μ') N hN t x v
  have hsmul_eq (a : F) (v : TwistedLoc (mkT μ') (hTinj μ') t) : (a ⊗ₜ[K] (1 : U)) • v = a • v :=
    twistedLocModule_tmul_one (K := K) (lie_smul_deformedVerma b F μ') (BL.f iβ) (mkT μ')
      (fun _ ↦ rfl) (hTinj μ') N hN t a v
  let v₀_μ' : TwistedLoc (mkT μ') (hTinj μ') t :=
    LocMod.mk (hT := hTinj μ') (deformedVermaGenerator b F μ') 0
  obtain ⟨ι₁, hι₁_gen, -⟩ := existsUnique_deformedVermaHom b F μ v₀_μ'
    (fun h ↦ by rw [hact_eq, hsmul_eq, hsing_μ'.1 h, hμ'_rel h])
    (fun x hx ↦ by rw [hact_eq, hsing_μ'.2 x hx])
  by_cases hker : LinearMap.ker ι₁ ≠ ⊥
  · obtain ⟨γ, v, -, hv_ker, hv0, hwt, hpos⟩ :=
      exists_singular_vector_of_ne_bot (F := F) (μF := μ) b hker
    have hγ0 : γ ≠ 0 := fun h0 ↦ by
      obtain ⟨a, ha⟩ := eq_smul_deformedVermaGenerator_of_weight b F μ
        (fun h ↦ by simpa [h0] using hwt h)
      have hιv0 : ι₁ v = 0 := hv_ker
      rw [ha, show a • deformedVermaGenerator b F μ =
        (a ⊗ₜ[K] (1 : U)) • deformedVermaGenerator b F μ from by
          rw [← algebraMap_smul (F ⊗[K] U) a]; rfl,
        ι₁.map_smul, hι₁_gen, hsmul_eq] at hιv0
      exact deformedVermaGenerator_ne_zero b F μ' (LocMod.mk_zero_eq_zero_iff.mp
        ((smul_eq_zero.mp hιv0).resolve_left fun hz ↦ hv0 (by rw [ha, hz, zero_smul])))
    have hγ_eq := hker_sing hγ0 hv0 hwt hpos
    exact ⟨v, hv0, fun h ↦ by simpa [hγ_eq] using hwt h, hpos⟩
  · push Not at hker
    have hι₁_inj : Function.Injective ι₁ := LinearMap.ker_eq_bot.mp hker
    let ι₁_F : DeformedVerma b F μ →ₗ[F] LocMod (mkT μ') (hTinj μ') :=
      { toFun := ι₁, map_add' := ι₁.map_add
        map_smul' := fun a u ↦ by
          change ι₁ (a • u) = a • ι₁ u
          rw [show a • u = (a ⊗ₜ[K] (1 : U)) • u by rw [← algebraMap_smul (F ⊗[K] U) a]; rfl,
            ι₁.map_smul, hsmul_eq] }
    have hι₁_L (x : L) (u : DeformedVerma b F μ) :
        ι₁_F ⁅x, u⁆ = twistAct (K := K) (lie_smul_deformedVerma b F μ') (BL.f iβ) (mkT μ')
          (fun _ ↦ rfl) (hTinj μ') N hN t x (ι₁_F u) := by
      change ι₁ ⁅x, u⁆ = _; rw [deformedVerma_lie_def, ι₁.map_smul, hact_eq]; rfl
    obtain ⟨hΦ_inj, hΦ_surj, hΦ_L_all⟩ :=
      locMod_extend_bijective_of_twistAct b F μ μ' (BL.f iβ) (mkT μ) (fun _ ↦ rfl) (hTinj μ)
        (mkT μ') (fun _ ↦ rfl) (hTinj μ') N hN t ι₁_F hι₁_inj hι₁_gen hι₁_L
    have hp_pos : 0 < (IsKilling.rootSystem H).pairingIn ℤ α' β :=
      (b.height_reflectionPerm_lt_iff hβ_supp).mp hlt_ht.2
    let p : ℕ := ((IsKilling.rootSystem H).pairingIn ℤ α' β).toNat
    have hp_cast : (p : ℤ) = (IsKilling.rootSystem H).pairingIn ℤ α' β :=
      Int.toNat_of_nonneg (le_of_lt hp_pos)
    let r : ℕ := m * p
    have hα''_root : (IsKilling.rootSystem H).root α'' =
        (IsKilling.rootSystem H).root α' - (p : K) • (IsKilling.rootSystem H).root β := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root]
      have hpairK : (IsKilling.rootSystem H).pairing α' β = (p : K) := by
        rw [← (IsKilling.rootSystem H).algebraMap_pairingIn ℤ α' β, ← hp_cast]; simp
      rw [hpairK]
    have hν₂_rel (h : H) :
        ν₂ h + (t - (r : F)) * algebraMap K F ((IsKilling.rootSystem H).root β h) =
          μ h - algebraMap K F ((m • (IsKilling.rootSystem H).root α') h) := by
      simp only [ν₂, LinearMap.sub_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
        LinearMap.smul_apply, smul_eq_mul, hα''_root, nsmul_eq_mul, map_mul, map_sub, map_natCast,
        r, Nat.cast_mul]
      linear_combination hμ'_rel h
    have ht'_ν₂ : ν₂ ((IsKilling.rootSystem H).coroot iβ) + (t - (r : F)) + 1 = 0 := by
      have h1 := hν₂_rel ((IsKilling.rootSystem H).coroot β)
      have h2 : (IsKilling.rootSystem H).root β ((IsKilling.rootSystem H).coroot β) = (2 : K) := by
        simpa [RootPairing.pairing] using (IsKilling.rootSystem H).pairing_same β
      have h3 : (IsKilling.rootSystem H).root α' ((IsKilling.rootSystem H).coroot β) = (p : K) := by
        have := (IsKilling.rootSystem H).algebraMap_pairingIn ℤ α' β
        rw [← hp_cast] at this; simpa [RootPairing.pairing] using this.symm
      have ht_def : t = μ ((IsKilling.rootSystem H).coroot β) + 1 := rfl
      change ν₂ ((IsKilling.rootSystem H).coroot β) + (t - (r : F)) + 1 = 0
      simp only [LinearMap.smul_apply, h2, h3, map_ofNat, nsmul_eq_mul, map_mul, map_natCast,
        r, Nat.cast_mul] at h1
      simp only [r, Nat.cast_mul]
      linear_combination h1 - ht_def
    have hsing_ν₂ := isSingular_mk_zero_twistAct b F ν₂ BL hh hf hpos_eq iβ
      (lie_smul_deformedVerma b F ν₂) (mkT ν₂) (fun _ ↦ rfl) (hTinj ν₂) N hN2 hN
      (t - (r : F)) ht'_ν₂
    let ψ_F : DeformedVerma b F ν₂ →ₗ[F] DeformedVerma b F μ' :=
      { toFun := ψ, map_add' := ψ.map_add
        map_smul' := fun a u ↦ by
          change ψ (a • u) = a • ψ u
          rw [← algebraMap_smul (F ⊗[K] U) a, ← algebraMap_smul (F ⊗[K] U) a, ψ.map_smul] }
    have hψ_L (x : L) (u : DeformedVerma b F ν₂) : ψ_F ⁅x, u⁆ = ⁅x, ψ_F u⁆ := by
      change ψ ⁅x, u⁆ = ⁅x, ψ u⁆; rw [deformedVerma_lie_def, deformedVerma_lie_def, ψ.map_smul]
    have hψ_T (u : DeformedVerma b F ν₂) : ψ_F (mkT ν₂ u) = mkT μ' (ψ_F u) := hψ_L (BL.f iβ) u
    let vtilde : LocMod (mkT μ') (hTinj μ') :=
      LocMod.map (hTinj ν₂) (hTinj μ') ψ_F hψ_T (((LocMod.shift (hTinj ν₂)) ^ r)
        (LocMod.mk (hT := hTinj ν₂) (deformedVermaGenerator b F ν₂) 0))
    have hvtilde_ne : vtilde ≠ 0 := by
      have hpow_ψ : ψ_F (((mkT ν₂) ^ r) (deformedVermaGenerator b F ν₂)) = ((mkT μ') ^ r) vIH := by
        have h1 : ∀ j u, ψ_F (((mkT ν₂) ^ j) u) = ((mkT μ') ^ j) (ψ_F u) := fun j ↦ by
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro u; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hψ_T, ihj]
        rw [h1, show ψ_F (deformedVermaGenerator b F ν₂) = vIH from hψ_gen]
      have hpow_inj : ∀ k : ℕ, Function.Injective ((mkT μ') ^ k) := fun k ↦ by
        induction k with
        | zero => exact Function.injective_id
        | succ k ihk => rw [pow_succ', Module.End.mul_eq_comp]; exact (hTinj μ').comp ihk
      intro h0
      dsimp only [vtilde] at h0
      rw [LocMod.shift_pow_mk, LocMod.map_mk, hpow_ψ, LocMod.mk_zero_eq_zero_iff] at h0
      exact hvIH_ne (hpow_inj r (h0.trans (map_zero _).symm))
    have hvtilde_wt (h : H) :
        twistAct (K := K) (lie_smul_deformedVerma b F μ') (BL.f iβ) (mkT μ') (fun _ ↦ rfl)
          (hTinj μ') N hN t (h : L) vtilde =
        (μ h - algebraMap K F ((m • (IsKilling.rootSystem H).root α') h)) • vtilde := by
      simp only [vtilde]
      rw [← LocMod.map_twistAct (lie_smul_deformedVerma b F ν₂) (lie_smul_deformedVerma b F μ')
        (BL.f iβ) (mkT ν₂) (fun _ ↦ rfl) (hTinj ν₂) (mkT μ') (fun _ ↦ rfl) (hTinj μ') N hN
        ψ_F hψ_L, ← twistAct_shift_pow, hsing_ν₂.1 h, hν₂_rel h, map_smul, map_smul]
    have hvtilde_pos (x : L) (hx : x ∈ positiveNilradical H b) :
        twistAct (K := K) (lie_smul_deformedVerma b F μ') (BL.f iβ) (mkT μ') (fun _ ↦ rfl)
          (hTinj μ') N hN t x vtilde = 0 := by
      simp only [vtilde]
      rw [← LocMod.map_twistAct (lie_smul_deformedVerma b F ν₂) (lie_smul_deformedVerma b F μ')
        (BL.f iβ) (mkT ν₂) (fun _ ↦ rfl) (hTinj ν₂) (mkT μ') (fun _ ↦ rfl) (hTinj μ') N hN
        ψ_F hψ_L, ← twistAct_shift_pow, hsing_ν₂.2 x hx, map_zero, map_zero]
    obtain ⟨w₀, hw₀_eq⟩ := hΦ_surj vtilde
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hvtilde_ne (by rw [← hw₀_eq, h0, map_zero])
    have hw₀_wt (h : H) :
        twistAct (K := K) (lie_smul_deformedVerma b F μ) (BL.f iβ) (mkT μ) (fun _ ↦ rfl)
          (hTinj μ) N hN 0 (h : L) w₀ =
        (μ h - algebraMap K F ((m • (IsKilling.rootSystem H).root α') h)) • w₀ :=
      hΦ_inj (by rw [hΦ_L_all, map_smul, hw₀_eq, hvtilde_wt h])
    have hw₀_pos (x : L) (hx : x ∈ positiveNilradical H b) :
        twistAct (K := K) (lie_smul_deformedVerma b F μ) (BL.f iβ) (mkT μ) (fun _ ↦ rfl)
          (hTinj μ) N hN 0 x w₀ = 0 :=
      hΦ_inj (by rw [hΦ_L_all, hw₀_eq, map_zero, hvtilde_pos x hx])
    obtain ⟨u, hu_eq⟩ := exists_mk_zero_of_singular_locMod (lie_smul_deformedVerma b F μ)
      (BL.sl2 iβ) (mkT μ) (fun _ ↦ rfl) (hTinj μ) N hN w₀
      (μ ((IsKilling.rootSystem H).coroot β) -
        algebraMap K F ((m • (IsKilling.rootSystem H).root α') ((IsKilling.rootSystem H).coroot β)))
      hcβ_ne (by rw [hh iβ]; exact hw₀_wt ((IsKilling.rootSystem H).coroot β))
      (hw₀_pos (BL.e iβ) (by rw [hpos_eq]; exact LieSubalgebra.subset_lieSpan ⟨iβ, rfl⟩))
    refine ⟨u, fun hu0 ↦ hw₀_ne (by rw [hu_eq, hu0, LocMod.mk_zero]), fun h ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hw₀_wt h
      rw [hu_eq, twistAct_zero_mk_zero, LocMod.smul_mk, LocMod.mk_eq_iff] at h1; simpa using h1
    · have h1 := hw₀_pos x hx
      rw [hu_eq, twistAct_zero_mk_zero, LocMod.mk_zero_eq_zero_iff] at h1; exact h1

/-- **Main inductive step via Mathieu twisting**: for any `g : W` such that `α' := g⁻¹(α) > 0`,
`DeformedVerma b L_α (twistedHyperplaneWeight B α g ((g⁻¹ * w) · lam))` contains a nonzero
singular vector of weight `μ - m • α'`, where `m := (w • (lam + ρ))(coroot α) > 0`. -/
private lemma exists_singular_vector_twistedHyperplaneVerma (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {lam : Dual K H}
    {α : H.root} {w : (IsKilling.rootSystem H).weylGroup}
    (m : ℕ) (hm0 : 0 < m)
    (hm_eq : (w • (lam + weylVector (IsKilling.rootSystem H) b))
      ((IsKilling.rootSystem H).coroot α) = (m : K)) :
    ∀ (n : ℕ) (g : (IsKilling.rootSystem H).weylGroup),
      (IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α ∈ posRoots (IsKilling.rootSystem H) b →
      (b.height ((IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α)).toNat ≤ n →
      let α' := (IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α
      let μ := twistedHyperplaneWeight B α g (dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam)
      ∃ v : DeformedVerma b (HyperplaneField B α) μ, v ≠ 0 ∧
        (∀ h : H, ⁅(h : L), v⁆ =
          (μ h - algebraMap K (HyperplaneField B α)
            ((m • (IsKilling.rootSystem H).root α') h)) • v) ∧
        (∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) := by
  intro n; induction n with
  | zero =>
    intro g hα' hle
    have hpos : 0 < b.height ((IsKilling.rootSystem H).weylGroupToPerm g⁻¹ α) :=
      (mem_posRoots (IsKilling.rootSystem H) b _).mp hα'
    omega
  | succ n ih =>
    intro g hα' hle α' μ
    have hpair_m : (dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam +
        weylVector (IsKilling.rootSystem H) b)
        ((IsKilling.rootSystem H).coroot α') = (m : K) := by
      rw [dotAction_def, sub_add_cancel, mul_smul]
      have h1 := lift_weylAct (H := H) g (w • (lam + weylVector (IsKilling.rootSystem H) b))
        (SymmetricAlgebra.ι K H ((IsKilling.rootSystem H).coroot α'))
      rw [weylAct_ι, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply,
        weylCorootRep_coroot, show (IsKilling.rootSystem H).weylGroupToPerm g α' = α by
          simp [α']] at h1
      rw [← h1, hm_eq]
    by_cases hsupp : α' ∈ b.support
    · have hμ_cor : μ ((IsKilling.rootSystem H).coroot α') =
          ((m - 1 : ℕ) : HyperplaneField B α) := by
        rw [twistedHyperplaneWeight_apply, weylCorootRep_coroot,
          show (IsKilling.rootSystem H).weylGroupToPerm g α' = α by simp [α'], map_add,
          ← formalCoroot_def B α, (hyperplaneQuotMap_eq_zero_iff B α _).mpr dvd_rfl, add_zero,
          show MvPowerSeries.C _ = algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K) _ by
            rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
          AlgHom.commutes]
        have hρ : (weylVector (IsKilling.rootSystem H) b)
            ((IsKilling.rootSystem H).coroot α') = 1 :=
          TauCeti.coroot'_weylVector (IsKilling.rootSystem H) b hsupp
        have hη : (dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam)
            ((IsKilling.rootSystem H).coroot α') = ((m - 1 : ℕ) : K) := by
          rw [LinearMap.add_apply, hρ] at hpair_m
          rw [Nat.cast_sub (Nat.succ_le_of_lt hm0), Nat.cast_one]; linear_combination hpair_m
        rw [hη, map_natCast]
      exact exists_singular_vector_simple_root b (HyperplaneField B α) μ hsupp hm0 hμ_cor
    · have hα'_pos : b.IsPos α' := (mem_posRoots (IsKilling.rootSystem H) b _).mp hα'
      obtain ⟨β, hβ_supp, hlt_ht⟩ := hα'_pos.exists_mem_support_height_reflectionPerm_lt hsupp
      let sβ := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β
      have hα''_eq : (IsKilling.rootSystem H).weylGroupToPerm (g * sβ)⁻¹ α =
          (IsKilling.rootSystem H).reflectionPerm β α' := by
        rw [mul_inv_rev, weylGroup_ofIdx_inv β, map_mul, Equiv.Perm.mul_apply]; rfl
      have hα''_pos : (IsKilling.rootSystem H).weylGroupToPerm (g * sβ)⁻¹ α ∈
          posRoots (IsKilling.rootSystem H) b := by rw [hα''_eq, mem_posRoots]; exact hlt_ht.1
      have hα''_ht :
          (b.height ((IsKilling.rootSystem H).weylGroupToPerm (g * sβ)⁻¹ α)).toNat ≤ n := by
        rw [hα''_eq]
        have h1 : 0 < b.height ((IsKilling.rootSystem H).reflectionPerm β α') := hlt_ht.1
        have h2 : (b.height α').toNat ≤ n + 1 := hle
        have h3 : b.height ((IsKilling.rootSystem H).reflectionPerm β α') < b.height α' := hlt_ht.2
        omega
      obtain ⟨vIH, hvIH_ne, hvIH_wt, hvIH_pos⟩ := ih (g * sβ) hα''_pos hα''_ht
      let _ : CharZero (HyperplaneField B α) := charZero_of_algebra_field (K := K) _
      obtain ⟨hμ'_rel, ht_μ'⟩ := twistedHyperplaneWeight_reflection_rel b B hβ_supp g w
      refine exists_singular_vector_mathieu_step b (HyperplaneField B α) hβ_supp hlt_ht
        hμ'_rel ht_μ' (fun hγ0 hv0 hwt hpos ↦ ?_) (fun k' hc ↦ ?_) vIH hvIH_ne
        (fun h ↦ by simpa only [hα''_eq] using hvIH_wt h) hvIH_pos
      · have hγ_eq := eq_smul_root_of_singular_twistedHyperplaneWeight b B α g
          (dotAction (IsKilling.rootSystem H) b (g⁻¹ * w) lam) hγ0 hv0 hwt hpos
        dsimp only at hγ_eq
        rwa [hpair_m, Nat.cast_smul_eq_nsmul K] at hγ_eq
      · have hc_eq : μ ((IsKilling.rootSystem H).coroot β) =
            algebraMap K (HyperplaneField B α) ((m • (IsKilling.rootSystem H).root α')
              ((IsKilling.rootSystem H).coroot β) + (k' : K)) := by
          rw [map_add, map_natCast]; linear_combination hc
        exact twistedHyperplaneWeight_coroot_notMem_range_K b B g _ hα'
          (TauCeti.support_subset_posRoots (IsKilling.rootSystem H) b hβ_supp)
          (fun h ↦ hsupp (show ((IsKilling.rootSystem H).weylGroupToPerm g⁻¹) α ∈ b.support from
            h ▸ hβ_supp)) _ hc_eq

/-- **Codimension-1 Verma embedding theorem on `L_α`**: for a dominant integral weight `lam`,
positive root `α`, and `w ∈ W` with `w⁻¹(α) > 0`, there exists an **injective**
`(L_α ⊗[K] U(L))`-linear homomorphism
`HyperplaneVerma b B α ((s_α * w) · lam) →ₗ[L_α ⊗[K] U(L)] HyperplaneVerma b B α (w · lam)`. -/
theorem exists_injective_hom_hyperplaneVerma (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {lam : Dual K H}
    (hdom : IsDominantIntegral b lam) {α : H.root} (hα : α ∈ posRoots (IsKilling.rootSystem H) b)
    {w : (IsKilling.rootSystem H).weylGroup}
    (hwpos : (IsKilling.rootSystem H).weylGroupToPerm w⁻¹ α ∈ posRoots (IsKilling.rootSystem H) b) :
    ∃ φ : HyperplaneVerma b B α
        (dotAction (IsKilling.rootSystem H) b
          (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α * w) lam) →ₗ[
        HyperplaneField B α ⊗[K] U]
      HyperplaneVerma b B α (dotAction (IsKilling.rootSystem H) b w lam),
      Function.Injective φ := by
  let Lα := HyperplaneField B α
  let sα := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α
  let β : H.root := (IsKilling.rootSystem H).weylGroupToPerm w⁻¹ α
  have hdom_shift : ∀ i ∈ b.support, ∃ n : ℕ,
      (IsKilling.rootSystem H).coroot' i (lam + weylVector (IsKilling.rootSystem H) b) =
        (n : K) + 1 := fun i hi ↦ by
    obtain ⟨n, hn⟩ := isDominantIntegral_iff.mp hdom i hi
    refine ⟨n, ?_⟩
    change (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot i) = _
    have hρ : (weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot i) = 1 :=
      TauCeti.coroot'_weylVector (IsKilling.rootSystem H) b hi
    rw [LinearMap.add_apply, hn, hρ]
  obtain ⟨m₀, hm₀⟩ := TauCeti.exists_coroot'_eq_natCast_add_one_of_mem_posRoots hdom_shift hwpos
  let m : ℕ := m₀ + 1
  have hm_eq : (w • (lam + weylVector (IsKilling.rootSystem H) b))
      ((IsKilling.rootSystem H).coroot α) = (m : K) := by
    have h1 := lift_weylAct (H := H) w (w • (lam + weylVector (IsKilling.rootSystem H) b))
      (SymmetricAlgebra.ι K H ((IsKilling.rootSystem H).coroot β))
    rw [weylAct_ι, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply,
      inv_smul_smul, weylCorootRep_coroot,
      show (IsKilling.rootSystem H).weylGroupToPerm w β = α by simp [β]] at h1
    change _ = ((m₀ + 1 : ℕ) : K)
    rw [h1, show (lam + weylVector (IsKilling.rootSystem H) b)
      ((IsKilling.rootSystem H).coroot β) = (m₀ : K) + 1 from hm₀, Nat.cast_add, Nat.cast_one]
  have h1α : (IsKilling.rootSystem H).weylGroupToPerm (1 : (IsKilling.rootSystem H).weylGroup)⁻¹ α ∈
      posRoots (IsKilling.rootSystem H) b := by simpa using hα
  have hsing_raw := exists_singular_vector_twistedHyperplaneVerma b B
    m (Nat.succ_pos m₀) hm_eq (b.height α).toNat 1 h1α (by simp)
  have hμ_eq : twistedHyperplaneWeight B α 1
        (dotAction (IsKilling.rootSystem H) b
          ((1 : (IsKilling.rootSystem H).weylGroup)⁻¹ * w) lam) =
      hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b w lam) := by
    rw [inv_one, one_mul, twistedHyperplaneWeight_one]
  have h1α_eq : (IsKilling.rootSystem H).weylGroupToPerm
      (1 : (IsKilling.rootSystem H).weylGroup)⁻¹ α = α := by simp
  have hsing_tr : ∀ {μ₁ μ₂ : H →ₗ[K] Lα} {γ₁ γ₂ : H.root}, μ₁ = μ₂ → γ₁ = γ₂ →
      (∃ v : DeformedVerma b Lα μ₁, v ≠ 0 ∧
        (∀ h : H, ⁅(h : L), v⁆ =
          (μ₁ h - algebraMap K Lα ((m • (IsKilling.rootSystem H).root γ₁) h)) • v) ∧
        (∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0)) →
      ∃ v : DeformedVerma b Lα μ₂, v ≠ 0 ∧
        (∀ h : H, ⁅(h : L), v⁆ =
          (μ₂ h - algebraMap K Lα ((m • (IsKilling.rootSystem H).root γ₂) h)) • v) ∧
        (∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) := by rintro μ₁ _ γ₁ _ rfl rfl h; exact h
  obtain ⟨v', hv'0, hv'_wt0, hv'_pos⟩ := hsing_tr hμ_eq h1α_eq hsing_raw
  have hdot_eq : dotAction (IsKilling.rootSystem H) b (sα * w) lam =
      dotAction (IsKilling.rootSystem H) b w lam - m • (IsKilling.rootSystem H).root α := by
    ext h
    rw [dotAction_def, dotAction_def, mul_smul, LinearMap.sub_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, LinearMap.smul_apply]
    change ((IsKilling.rootSystem H).reflection α _) h - _ = _
    rw [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      show ((IsKilling.rootSystem H).coroot' α)
        (w • (lam + weylVector (IsKilling.rootSystem H) b)) = (m : K) from hm_eq,
      nsmul_eq_mul]; ring
  have hwt_eq : ∀ h : H,
      hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b (sα * w) lam) h =
        hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b w lam) h -
          algebraMap K Lα ((m • (IsKilling.rootSystem H).root α) h) := fun h ↦ by
    rw [hdot_eq, hyperplaneWeight_apply, hyperplaneWeight_apply, formalWeight_apply,
      formalWeight_apply, LinearMap.sub_apply, map_sub, map_add, map_add, map_sub]
    have hC (c : K) : hyperplaneQuotMap B α (MvPowerSeries.C c) = algebraMap K Lα c := by
      rw [show MvPowerSeries.C c = algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K) c by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
        AlgHom.commutes]
    rw [hC, hC]; ring
  obtain ⟨φ, hφ_gen, -⟩ := existsUnique_deformedVermaHom b Lα
    (hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b (sα * w) lam)) v'
    (fun h ↦ by
      rw [← deformedVerma_lie_def]
      change ⁅(h : L), v'⁆ = algebraMap Lα (Lα ⊗[K] U)
        (hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b (sα * w) lam) h) • v'
      rw [algebraMap_smul, hwt_eq h]; exact hv'_wt0 h)
    (fun x hx ↦ by rw [← deformedVerma_lie_def]; exact hv'_pos x hx)
  have hneg : ¬ b.IsPos ((IsKilling.rootSystem H).weylGroupToPerm (sα * w)⁻¹ α) := by
    have hperm : (IsKilling.rootSystem H).weylGroupToPerm (sα * w)⁻¹ α =
        (IsKilling.rootSystem H).reflectionPerm β β := by
      refine (IsKilling.rootSystem H).root.injective ?_
      rw [← (IsKilling.rootSystem H).weylGroup_apply_root, mul_inv_rev, weylGroup_ofIdx_inv α,
        mul_smul, show sα • (IsKilling.rootSystem H).root α = -(IsKilling.rootSystem H).root α from
          (IsKilling.rootSystem H).reflection_apply_self α,
        smul_neg, (IsKilling.rootSystem H).weylGroup_apply_root,
        RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    rw [hperm]
    change ¬ 0 < b.height ((IsKilling.rootSystem H).reflectionPerm β β)
    rw [b.height_reflectionPerm, RootPairing.pairingIn_same]
    have hβpos : 0 < b.height β := (mem_posRoots (IsKilling.rootSystem H) b _).mp hwpos
    omega
  have hsimple := isSimpleModule_hyperplaneVerma_of_isNeg b B hdom hα hneg
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
    have h0 : φ (deformedVermaGenerator b Lα _) = 0 := by
      change deformedVermaGenerator b Lα _ ∈ LinearMap.ker φ
      rw [htop]; exact Submodule.mem_top
    exact hv'0 (hφ_gen ▸ h0)
  exact ⟨φ, LinearMap.ker_eq_bot.mp
    ((hsimple.eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right hker_ne_top)⟩

end HyperplaneEmbedding

end LieModule
