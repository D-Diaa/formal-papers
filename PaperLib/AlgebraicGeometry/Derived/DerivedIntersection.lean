module

public import PaperLib.AlgebraicGeometry.Derived.SerreMultiplicity
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.KoszulComplex.Regular

import PaperLib.RingTheory.Regular.Homology
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Koszul Complete Intersections, Principal Cartier Divisors, and Excess `Tor` Separation

Building on `PaperLib.AlgebraicGeometry.Derived.SerreMultiplicity`, this module proves acyclicity
of tensored Koszul complexes along weakly `N`-regular sequences, deduces higher-`Tor` vanishing and
classical colength agreement for proper complete intersections, computes `Tor` and Serre's
intersection multiplicity for principal effective Cartier divisors (exhibiting improper
self-intersection cancellation `χ^R(R ⧸ (f), R ⧸ (f)) = 0` against positive classical colength), and
constructs concrete proper vs improper intersection witnesses on `Spec ℤ` and `𝔸²_k`.

## Main declarations

* `TauCeti.koszulTensorExactAt_of_isWeaklyRegular`, `ModuleCat.koszulProjectiveResolution`,
  `ModuleCat.isZero_Tor_succ_quotient_span_of_isWeaklyRegular`,
  `ModuleCat.isSerreTorAdmissible_quotient_span_of_isWeaklyRegular`,
  `ModuleCat.serreIntersectionMultiplicity_quotient_span_of_isWeaklyRegular`.
* `ModuleCat.torZeroQuotientSpanSingletonEquiv`,
  `ModuleCat.isSerreTorAdmissible_quotient_span_singleton`,
  `ModuleCat.serreIntersectionMultiplicity_quotient_span_singleton`,
  `ModuleCat.serreIntersectionMultiplicity_quotient_span_singleton_self`,
  `ModuleCat.length_tensor_quotient_span_singleton_self_pos`.
* `ModuleCat.serreIntersectionMultiplicity_int_quotient_distinct_primes`,
  `ModuleCat.isZero_Tor_succ_mvPolynomial_axes`,
  `ModuleCat.serreIntersectionMultiplicity_mvPolynomial_axes`,
  `ModuleCat.serreIntersectionMultiplicity_int_quotient_prime_self`,
  `ModuleCat.exists_nontrivial_serreTorAdmissible_and_not_admissible`.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

universe u

namespace TauCeti
open CliffordAlgebra

section KoszulCoefficientRegular
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

private lemma rTensor_eq {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (N : Type u) [AddCommGroup N] [Module R N] {f g : A →ₗ[R] B}
    (h : ∀ a, f a = g a) (z : A ⊗[R] N) : LinearMap.rTensor N f z = LinearMap.rTensor N g z :=
  congr(LinearMap.rTensor N $(LinearMap.ext h) z)

private theorem mem_range_koszulTensorDiff_coprod (φ : Module.Dual R M) (x : R)
    (N : Type u) [AddCommGroup N] [Module R N] (k : ℕ)
    (hex : Function.Exact (LinearMap.rTensor N (koszulDifferential φ (k + 1)))
      (LinearMap.rTensor N (koszulDifferential φ k)))
    (z : ⋀[R]^(k + 1) (M × R) ⊗[R] N)
    (hz : LinearMap.rTensor N
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) k) z = 0)
    (hb : LinearMap.rTensor N (exteriorPower.map k (LinearMap.fst R M R))
        (LinearMap.rTensor N (koszulDifferential (LinearMap.snd R M R) k) z) ∈
      LinearMap.range (LinearMap.rTensor N (koszulDifferential φ k))) :
    z ∈ LinearMap.range (LinearMap.rTensor N
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1))) := by
  obtain ⟨c, hc⟩ := hb
  have hfst : LinearMap.rTensor N (exteriorPower.map k (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) k) z =
      LinearMap.rTensor N (koszulDifferential φ k ∘ₗ
        exteriorPower.map (k + 1) (LinearMap.fst R M R) +
        x • (exteriorPower.map k (LinearMap.fst R M R) ∘ₗ
          koszulDifferential (LinearMap.snd R M R) k)) z :=
    rTensor_eq N (map_fst_koszulDifferential_coprod φ x k) z
  simp only [LinearMap.rTensor_comp, LinearMap.rTensor_add, LinearMap.rTensor_smul,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, map_zero] at hfst
  obtain ⟨u, hu⟩ := (hex (LinearMap.rTensor N (exteriorPower.map (k + 1) (LinearMap.fst R M R)) z +
    x • c)).1 (by rw [map_add, map_smul, hc, ← hfst])
  refine ⟨LinearMap.rTensor N (exteriorPower.map (k + 2) (LinearMap.inl R M R)) u -
    LinearMap.rTensor N (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) (k + 1) ∘ₗ
      exteriorPower.map (k + 1) (LinearMap.inl R M R)) c, ?_⟩
  have hu' : LinearMap.rTensor N
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1))
      (LinearMap.rTensor N (exteriorPower.map (k + 2) (LinearMap.inl R M R)) u) =
    LinearMap.rTensor N (exteriorPower.map (k + 1) (LinearMap.inl R M R))
      (LinearMap.rTensor N (koszulDifferential φ (k + 1)) u) := by
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
      koszulDifferential_comp_map _ (LinearMap.coprod_inl φ _) (k + 1)]
  have hc' : LinearMap.rTensor N (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x))
        (k + 1) ∘ₗ (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) (k + 1) ∘ₗ
          exteriorPower.map (k + 1) (LinearMap.inl R M R)) +
        (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) k ∘ₗ
          exteriorPower.map k (LinearMap.inl R M R)) ∘ₗ koszulDifferential φ k) c =
      LinearMap.rTensor N (x • exteriorPower.map (k + 1) (LinearMap.inl R M R)) c :=
    rTensor_eq N (fun w ↦ Subtype.ext <| by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        coe_koszulDifferential_apply, Submodule.coe_add, Submodule.coe_smul, exteriorPower.coe_map,
        ExteriorAlgebra.coe_wedgeLeft_apply, ExteriorAlgebra.contractLeft_coprod_ι_inr_mul,
        ExteriorAlgebra.contractLeft_coprod_map_inl, sub_add_cancel]) c
  have hid : LinearMap.rTensor N (exteriorPower.map (k + 1) (LinearMap.inl R M R) ∘ₗ
        exteriorPower.map (k + 1) (LinearMap.fst R M R) +
      (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) k ∘ₗ
        exteriorPower.map k (LinearMap.inl R M R)) ∘ₗ
        (exteriorPower.map k (LinearMap.fst R M R) ∘ₗ
          koszulDifferential (LinearMap.snd R M R) k)) z =
      LinearMap.rTensor N LinearMap.id z :=
    rTensor_eq N (fun w ↦ Subtype.ext <| by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_add,
        exteriorPower.coe_map, ExteriorAlgebra.coe_wedgeLeft_apply, coe_koszulDifferential_apply,
        ExteriorAlgebra.map_inl_map_fst_add_ι_inr_mul_contractLeft_snd]) z
  simp only [LinearMap.rTensor_add, LinearMap.rTensor_comp, LinearMap.rTensor_smul,
    LinearMap.rTensor_id, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hc] at hc' hid
  rw [map_sub, LinearMap.rTensor_comp_apply, hu', hu, map_add, map_smul, ← hc']
  exact (by abel : _ = _).trans hid

private theorem exact_koszulTensorDiff_coprod_succ (φ : Module.Dual R M) (x : R)
    (N : Type u) [AddCommGroup N] [Module R N] (k : ℕ)
    (h₁ : Function.Exact (LinearMap.rTensor N (koszulDifferential φ (k + 2)))
      (LinearMap.rTensor N (koszulDifferential φ (k + 1))))
    (h₀ : Function.Exact (LinearMap.rTensor N (koszulDifferential φ (k + 1)))
      (LinearMap.rTensor N (koszulDifferential φ k))) :
    Function.Exact
      (LinearMap.rTensor N
        (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 2)))
      (LinearMap.rTensor N
        (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1))) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (by rw [← LinearMap.rTensor_comp, koszulDifferential_comp_koszulDifferential,
      LinearMap.rTensor_zero])
    fun z hz ↦ mem_range_koszulTensorDiff_coprod φ x N (k + 1) h₁ z hz ((h₀ _).1 ?_)
  have hanti : LinearMap.rTensor N (koszulDifferential φ k ∘ₗ
      (exteriorPower.map (k + 1) (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) (k + 1)) +
      (exteriorPower.map k (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) k) ∘ₗ
        koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1)) z =
      LinearMap.rTensor N 0 z :=
    rTensor_eq N (fun w ↦ Subtype.ext <| by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_add,
        ZeroMemClass.coe_zero, coe_koszulDifferential_apply, exteriorPower.coe_map]
      rw [ExteriorAlgebra.contractLeft_map_fst_contractLeft_snd φ x w.1, neg_add_cancel]) z
  simpa only [LinearMap.rTensor_add, LinearMap.rTensor_comp, LinearMap.rTensor_zero,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, hz, map_zero, add_zero] using
    hanti

private theorem exact_koszulTensorDiff_coprod_zero (φ : Module.Dual R M) (x : R)
    (N : Type u) [AddCommGroup N] [Module R N]
    (hx : IsSMulRegular (N ⧸ (LinearMap.range φ • (⊤ : Submodule R N))) x)
    (h₀ : Function.Exact (LinearMap.rTensor N (koszulDifferential φ 1))
      (LinearMap.rTensor N (koszulDifferential φ 0))) :
    Function.Exact
      (LinearMap.rTensor N (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) 1))
      (LinearMap.rTensor N
        (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) 0)) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (by rw [← LinearMap.rTensor_comp, koszulDifferential_comp_koszulDifferential,
      LinearMap.rTensor_zero])
    fun z hz ↦ mem_range_koszulTensorDiff_coprod φ x N 0 h₀ z hz ?_
  set b := LinearMap.rTensor N (exteriorPower.map 0 (LinearMap.fst R M R))
    (LinearMap.rTensor N (koszulDifferential (LinearMap.snd R M R) 0) z)
  have hxb : x • b ∈ LinearMap.range (LinearMap.rTensor N (koszulDifferential φ 0)) := by
    refine ⟨(-1 : ℤ) • LinearMap.rTensor N (exteriorPower.map 1 (LinearMap.fst R M R)) z, ?_⟩
    have hadd : LinearMap.rTensor N (exteriorPower.map 0 (LinearMap.fst R M R) ∘ₗ
          koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) 0) z =
        LinearMap.rTensor N (koszulDifferential φ 0 ∘ₗ
          exteriorPower.map 1 (LinearMap.fst R M R) +
          x • (exteriorPower.map 0 (LinearMap.fst R M R) ∘ₗ
            koszulDifferential (LinearMap.snd R M R) 0)) z :=
      rTensor_eq N (map_fst_koszulDifferential_coprod φ x 0) z
    simp only [LinearMap.rTensor_comp, LinearMap.rTensor_add, LinearMap.rTensor_smul,
      LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, map_zero] at hadd
    rw [map_zsmul, neg_one_zsmul]; exact neg_eq_iff_add_eq_zero.mpr hadd.symm
  let e₀ : (⋀[R]^0 M ⊗[R] N) ≃ₗ[R] N :=
    (exteriorPower.zeroEquiv R M).rTensor N ≪≫ₗ TensorProduct.lid R N
  have hrange : (LinearMap.range (LinearMap.rTensor N (koszulDifferential φ 0))).map
      e₀.toLinearMap = LinearMap.range φ • (⊤ : Submodule R N) := by
    rw [← LinearMap.range_comp]
    have he₀ : e₀.toLinearMap ∘ₗ LinearMap.rTensor N (koszulDifferential φ 0) =
        ((TensorProduct.lid R N).toLinearMap ∘ₗ LinearMap.rTensor N φ) ∘ₗ
          LinearMap.rTensor N (exteriorPower.oneEquiv R M).toLinearMap :=
      TensorProduct.ext' fun u y ↦ by simp [e₀]
    rw [he₀, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (LinearMap.rTensor_surjective N (exteriorPower.oneEquiv R M).surjective))]
    refine le_antisymm (LinearMap.range_le_iff_comap.mpr <| eq_top_iff.mpr fun w _ ↦ ?_)
      (Submodule.smul_le.mpr fun r ⟨m, hm⟩ y _ ↦ ⟨m ⊗ₜ[R] y, by simp [hm]⟩)
    exact TensorProduct.inductionOn w
      (fun m y ↦ by
        simpa using Submodule.smul_mem_smul (LinearMap.mem_range_self φ m) Submodule.mem_top)
      (fun _ _ hu hv ↦ by rw [Submodule.mem_comap, map_add]; exact add_mem hu hv)
  have h₁ : e₀ b ∈ LinearMap.range φ • (⊤ : Submodule R N) :=
    (isSMulRegular_on_quot_iff_lsmul_comap_le _ _).1 hx <| by
      rw [Submodule.mem_comap, LinearMap.lsmul_apply, ← map_smul, ← hrange]
      exact Submodule.mem_map_of_mem hxb
  rw [← hrange] at h₁; obtain ⟨y, hy, hyb⟩ := h₁; rwa [← e₀.injective hyb]

private theorem exact_koszulTensorDiff_of_retract {P : Type u} [AddCommGroup P] [Module R P]
    {φ : Module.Dual R M} {ψ : Module.Dual R P} (N : Type u) [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] P) (h : P →ₗ[R] M) (hhg : h ∘ₗ g = LinearMap.id) (hψ : φ ∘ₗ h = ψ) (n : ℕ)
    (hex : Function.Exact (LinearMap.rTensor N (koszulDifferential ψ (n + 1)))
      (LinearMap.rTensor N (koszulDifferential ψ n))) :
    Function.Exact (LinearMap.rTensor N (koszulDifferential φ (n + 1)))
      (LinearMap.rTensor N (koszulDifferential φ n)) := by
  have hφ : ψ ∘ₗ g = φ := by rw [← hψ, LinearMap.comp_assoc, hhg, LinearMap.comp_id]
  refine LinearMap.exact_of_comp_of_mem_range
    (by rw [← LinearMap.rTensor_comp, koszulDifferential_comp_koszulDifferential,
      LinearMap.rTensor_zero])
    fun z hz ↦ ?_
  obtain ⟨y, hy⟩ := (hex (LinearMap.rTensor N (exteriorPower.map (n + 1) g) z)).1 (by
    rw [← LinearMap.rTensor_comp_apply, koszulDifferential_comp_map _ hφ n,
      LinearMap.rTensor_comp_apply, hz, map_zero])
  exact ⟨LinearMap.rTensor N (exteriorPower.map (n + 2) h) y, by
    rw [← LinearMap.rTensor_comp_apply, koszulDifferential_comp_map _ hψ (n + 1),
      LinearMap.rTensor_comp_apply, hy, ← LinearMap.rTensor_comp_apply, ← exteriorPower.map_comp,
      hhg, exteriorPower.map_id, LinearMap.rTensor_id, LinearMap.id_apply]⟩

private theorem exact_rTensor_koszulDifferential_of_isWeaklyRegular {r : ℕ} (x : Fin r → R)
    (N : Type u) [AddCommGroup N] [Module R N]
    (hxN : RingTheory.Sequence.IsWeaklyRegular N (List.ofFn x)) (k : ℕ) :
    Function.Exact
      (LinearMap.rTensor N (koszulDifferential (Fintype.linearCombination R x) (k + 1)))
      (LinearMap.rTensor N (koszulDifferential (Fintype.linearCombination R x) k)) := by
  induction r generalizing k with
  | zero =>
    intro z
    have : Subsingleton (⋀[R]^(k + 1) (Fin 0 → R)) := by
      rcases subsingleton_or_nontrivial R with _ | _
      · exact Module.subsingleton R _
      · exact ⟨fun a b ↦ (exteriorPower.eq_zero_of_finrank_lt (k + 1)
          (by rw [Module.finrank_zero_of_subsingleton]; omega) a).trans
          (exteriorPower.eq_zero_of_finrank_lt (k + 1)
            (by rw [Module.finrank_zero_of_subsingleton]; omega) b).symm⟩
    obtain rfl : z = 0 := TensorProduct.inductionOn z
      (fun a y ↦ by rw [Subsingleton.elim a 0, TensorProduct.zero_tmul])
      (fun _ _ hu hv ↦ by rw [hu, hv, add_zero])
    exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ map_zero _⟩
  | succ r ih =>
    rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hxN
    obtain ⟨hx₁, hx₂⟩ := hxN
    set x' : Fin r → R := fun i ↦ x i.castSucc
    have hrange : Ideal.ofList (List.ofFn x') =
        LinearMap.range (Fintype.linearCombination R x') := by
      rw [Fintype.range_linearCombination, Ideal.ofList]; congr 1; ext s; simp [List.mem_ofFn]
    rw [hrange] at hx₂
    have hexact : ∀ m, Function.Exact
        (LinearMap.rTensor N (koszulDifferential ((Fintype.linearCombination R x').coprod
          (LinearMap.toSpanSingleton R R (x (Fin.last r)))) (m + 1)))
        (LinearMap.rTensor N (koszulDifferential ((Fintype.linearCombination R x').coprod
          (LinearMap.toSpanSingleton R R (x (Fin.last r)))) m))
    | 0 => exact_koszulTensorDiff_coprod_zero _ _ N hx₂ (ih x' hx₁ 0)
    | m + 1 => exact_koszulTensorDiff_coprod_succ _ _ N m (ih x' hx₁ (m + 1)) (ih x' hx₁ m)
    exact exact_koszulTensorDiff_of_retract N
      ((LinearMap.pi fun i : Fin r ↦ LinearMap.proj i.castSucc).prod (LinearMap.proj (Fin.last r)))
      (LinearMap.pi fun i : Fin (r + 1) ↦ Fin.lastCases (LinearMap.snd R (Fin r → R) R)
        (fun j ↦ LinearMap.proj j ∘ₗ LinearMap.fst R (Fin r → R) R) i)
      (LinearMap.ext fun v ↦ funext fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)
      (by ext v <;> simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, x']) k (hexact k)

/-- **Acyclicity of the tensored Koszul complex of a weakly `N`-regular sequence** `x`:
`K(x) ⊗_R N` is exact in every positive degree `k + 1`. -/
theorem koszulTensorExactAt_of_isWeaklyRegular {r : ℕ} (x : Fin r → R) (N : ModuleCat.{u} R)
    (hxN : RingTheory.Sequence.IsWeaklyRegular N (List.ofFn x)) (k : ℕ) :
    ((((tensorRight N).mapHomologicalComplex (.down ℕ)).obj
      (koszulComplex (Fintype.linearCombination R x)))).ExactAt (k + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  have hd (m : ℕ) : (((tensorRight N).map
      ((koszulComplex (Fintype.linearCombination R x)).d (m + 1) m))).hom =
      LinearMap.rTensor N (koszulDifferential (Fintype.linearCombination R x) m) :=
    TensorProduct.ext' fun (w : ⋀[R]^(m + 1) (Fin r → R)) (y : N) ↦ by
      change ((koszulComplex (Fintype.linearCombination R x)).d (m + 1) m).hom w ⊗ₜ[R] y = _
      rw [koszulComplex_d_apply]; rfl
  change Function.Exact
    (((tensorRight N).map ((koszulComplex (Fintype.linearCombination R x)).d (k + 2) (k + 1)))).hom
    (((tensorRight N).map ((koszulComplex (Fintype.linearCombination R x)).d (k + 1) k))).hom
  rw [hd (k + 1), hd k]
  exact exact_rTensor_koszulDifferential_of_isWeaklyRegular x N hxN k
end KoszulCoefficientRegular
end TauCeti

namespace ModuleCat
open TauCeti

section KoszulCompleteIntersection
variable {R : Type u} [CommRing R]

/-- Projective resolution of `R ⧸ Ideal.span (Set.range x)` by `koszulComplex` when `x` is weakly
regular in `R`. -/
@[expose] def koszulProjectiveResolution {r : ℕ} (x : Fin r → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) :=
  let K := koszulComplex (Fintype.linearCombination R x)
  let e : K.opcycles 0 ≅ ModuleCat.of R (R ⧸ Ideal.span (Set.range x)) :=
    K.isoHomologyι₀.symm ≪≫ (koszulComplex.homologyZeroEquivSpan x).toModuleIso
  { complex := K
    projective n := by
      rw [koszulComplex_X]; exact ModuleCat.projective_of_categoryTheory_projective _
    π := (K.toSingle₀Equiv _).symm ⟨K.pOpcycles 0 ≫ e.hom, by simp⟩
    quasiIso := ⟨fun
      | 0 => by
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · dsimp; simp only [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
          let S₀ := ShortComplex.mk (K.d 1 0) (K.pOpcycles 0) (by simp)
          exact ⟨ShortComplex.exact_of_iso
            (ShortComplex.isoMk (S₁ := S₀) (Iso.refl _) (Iso.refl _) e (by simp [S₀])
              (by simp [S₀]))
            (ShortComplex.exact_of_g_is_cokernel S₀ (K.opcyclesIsCokernel 1 0 (by simp))),
            epi_comp _ _⟩
        all_goals rfl
      | m + 1 => (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
          (koszulComplex.exactAt_of_isWeaklyRegular x hx m)⟩ }

/-- The underlying chain complex of `koszulProjectiveResolution x hx` is the Koszul complex. -/
@[simp, grind =]
theorem koszulProjectiveResolution_complex {r : ℕ} (x : Fin r → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (koszulProjectiveResolution x hx).complex =
      koszulComplex (Fintype.linearCombination R x) := rfl

/-- **Koszul complete-intersection vanishing of higher `Tor`**: if `x` is weakly regular in `R` and
on `N`, then `Tor_{k+1}^R(R ⧸ (x), N) = 0` for all `k : ℕ`. -/
theorem isZero_Tor_succ_quotient_span_of_isWeaklyRegular {r : ℕ} (x : Fin r → R)
    (hxR : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (N : Type u) [AddCommGroup N] [Module R N]
    (hxN : RingTheory.Sequence.IsWeaklyRegular N (List.ofFn x)) (k : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R (R ⧸ Ideal.span (Set.range x)))).obj (ModuleCat.of R N)) :=
  (koszulTensorExactAt_of_isWeaklyRegular x (ModuleCat.of R N) hxN k :
    ((((tensorRight (ModuleCat.of R N)).mapHomologicalComplex (.down ℕ)).obj
      (koszulProjectiveResolution x hxR).complex)).ExactAt (k + 1)).isZero_homology.of_iso
    (torIsoLeftResolutionHomology (koszulProjectiveResolution x hxR) (ModuleCat.of R N) (k + 1))

/-- Admissibility of `(R ⧸ (x), N)` when `x` is weakly regular in `R` and on `N` and `N ⧸ (x)N` has
finite length over `R`. -/
theorem isSerreTorAdmissible_quotient_span_of_isWeaklyRegular {r : ℕ} (x : Fin r → R)
    (hxR : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (N : Type u) [AddCommGroup N] [Module R N]
    (hxN : RingTheory.Sequence.IsWeaklyRegular N (List.ofFn x))
    (hfin : IsFiniteLength R (N ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule R N)))) :
    IsSerreTorAdmissible (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) (ModuleCat.of R N) := by
  refine isSerreTorAdmissible_of_boundedBy_one (fun n hn ↦ ?_)
    ((TensorProduct.quotTensorEquivQuotSMul N (Ideal.span (Set.range x))).symm.isFiniteLength hfin)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
  exact isZero_Tor_succ_quotient_span_of_isWeaklyRegular x hxR N hxN k

/-- **Classical colength agreement for proper complete intersections**:
`χ^R(R ⧸ I, N) = ℓ_R((R ⧸ I) ⊗[R] N) = ℓ_R(N ⧸ (I • ⊤))`. -/
theorem serreIntersectionMultiplicity_quotient_span_of_isWeaklyRegular {r : ℕ} (x : Fin r → R)
    (hxR : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (N : Type u) [AddCommGroup N] [Module R N]
    (hxN : RingTheory.Sequence.IsWeaklyRegular N (List.ofFn x))
    (hfin : IsFiniteLength R (N ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule R N)))) :
    let I := Ideal.span (Set.range x)
    let hfinT : IsFiniteLength R ((R ⧸ I) ⊗[R] N) :=
      Module.length_ne_top_iff.mp ((TensorProduct.quotTensorEquivQuotSMul N I).length_eq ▸
        Module.length_ne_top_iff.mpr hfin)
    serreIntersectionMultiplicity
        (isSerreTorAdmissible_quotient_span_of_isWeaklyRegular x hxR N hxN hfin) =
      (((Module.length R ((R ⧸ I) ⊗[R] N)).untop (Module.length_ne_top_iff.mpr hfinT) : ℕ) : ℤ) ∧
    serreIntersectionMultiplicity
        (isSerreTorAdmissible_quotient_span_of_isWeaklyRegular x hxR N hxN hfin) =
      (((Module.length R (N ⧸ (I • (⊤ : Submodule R N)))).untop
        (Module.length_ne_top_iff.mpr hfin) : ℕ) : ℤ) := by
  intro I hfinT
  have hB : IsSerreTorBoundedBy (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N) 1 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
    exact isZero_Tor_succ_quotient_span_of_isWeaklyRegular x hxR N hxN k
  have h1 := serreIntersectionMultiplicity_of_boundedBy_one hB hfinT
  exact ⟨h1, h1.trans (congrArg Nat.cast (ENat.natCast_inj.mp ((WithTop.coe_untop _ _).trans
    ((TensorProduct.quotTensorEquivQuotSMul N I).length_eq.trans (WithTop.coe_untop _ _).symm))))⟩
end KoszulCompleteIntersection

section PrincipalDivisor
variable {R : Type u} [CommRing R]

/-- Explicit `R`-linear equivalence `Tor_0^R(R ⧸ (f), N) ≃ₗ[R] N ⧸ (Ideal.span {f} • ⊤)`. -/
@[expose] def torZeroQuotientSpanSingletonEquiv (f : R) (N : Type u) [AddCommGroup N] [Module R N] :
    (((Tor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ Ideal.span {f}))).obj
      (ModuleCat.of R N)) ≃ₗ[R] N ⧸ (Ideal.span {f} • (⊤ : Submodule R N)) :=
  torZeroEquiv (ModuleCat.of R (R ⧸ Ideal.span {f})) (ModuleCat.of R N) ≪≫ₗ
    TensorProduct.quotTensorEquivQuotSMul N (Ideal.span {f})

/-- Forward evaluation formula for `torZeroQuotientSpanSingletonEquiv`. -/
@[simp, grind =]
theorem torZeroQuotientSpanSingletonEquiv_apply (f : R) (N : Type u)
    [AddCommGroup N] [Module R N]
    (z : ((Tor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ Ideal.span {f}))).obj
      (ModuleCat.of R N)) :
    torZeroQuotientSpanSingletonEquiv f N z =
      TensorProduct.quotTensorEquivQuotSMul N (Ideal.span {f})
        (torZeroEquiv (ModuleCat.of R (R ⧸ Ideal.span {f})) (ModuleCat.of R N) z) := rfl

/-- Inverse evaluation formula for `torZeroQuotientSpanSingletonEquiv`. -/
@[simp, grind =]
theorem torZeroQuotientSpanSingletonEquiv_symm_apply (f : R) (N : Type u)
    [AddCommGroup N] [Module R N]
    (q : N ⧸ (Ideal.span {f} • (⊤ : Submodule R N))) :
    (torZeroQuotientSpanSingletonEquiv f N).symm q =
      (torZeroEquiv (ModuleCat.of R (R ⧸ Ideal.span {f})) (ModuleCat.of R N)).symm
        ((TensorProduct.quotTensorEquivQuotSMul N (Ideal.span {f})).symm q) := rfl

/-- Admissibility of `(R ⧸ (f), N)` for regular `f` when `N ⧸ fN` and `N[f]` have finite length. -/
theorem isSerreTorAdmissible_quotient_span_singleton {f : R} (hf : IsSMulRegular R f)
    {N : Type u} [AddCommGroup N] [Module R N]
    (hfin₀ : IsFiniteLength R (N ⧸ (Ideal.span {f} • (⊤ : Submodule R N))))
    (hfin₁ : IsFiniteLength R (LinearMap.ker (DistribSMul.toLinearMap R N f))) :
    IsSerreTorAdmissible (ModuleCat.of R (R ⧸ Ideal.span {f})) (ModuleCat.of R N) := by
  refine isSerreTorAdmissible_of_boundedBy (B := 2) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
    exact isZero_Tor_add_two_quotient_span_singleton hf (ModuleCat.of R N) k
  · match n, hn with
    | 0, _ =>
      exact (torZeroQuotientSpanSingletonEquiv f N).symm.isFiniteLength hfin₀
    | 1, _ =>
      exact (torOneQuotientSpanSingletonLinearEquiv hf (ModuleCat.of R N)).symm.isFiniteLength hfin₁

/-- **Principal-divisor multiplicity formula**: `χ^R(R ⧸ (f), N) = ℓ_R(N ⧸ fN) - ℓ_R(N[f])`. -/
theorem serreIntersectionMultiplicity_quotient_span_singleton {f : R} (hf : IsSMulRegular R f)
    {N : Type u} [AddCommGroup N] [Module R N]
    (hfin₀ : IsFiniteLength R (N ⧸ (Ideal.span {f} • (⊤ : Submodule R N))))
    (hfin₁ : IsFiniteLength R (LinearMap.ker (DistribSMul.toLinearMap R N f))) :
    serreIntersectionMultiplicity
        (isSerreTorAdmissible_quotient_span_singleton hf hfin₀ hfin₁) =
      (((Module.length R (N ⧸ (Ideal.span {f} • (⊤ : Submodule R N)))).untop
          (Module.length_ne_top_iff.mpr hfin₀) : ℕ) : ℤ) -
        (((Module.length R (LinearMap.ker (DistribSMul.toLinearMap R N f))).untop
          (Module.length_ne_top_iff.mpr hfin₁) : ℕ) : ℤ) := by
  have hB : IsSerreTorBoundedBy (ModuleCat.of R (R ⧸ Ideal.span {f})) (ModuleCat.of R N) 2 :=
    fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
      exact isZero_Tor_add_two_quotient_span_singleton hf (ModuleCat.of R N) k
  rw [serreIntersectionMultiplicity_eq_truncated _ hB (fun n _ ↦
      (isSerreTorAdmissible_quotient_span_singleton hf hfin₀ hfin₁).isFiniteLength n),
    truncatedSerreMultiplicity_succ, truncatedSerreMultiplicity_succ,
    truncatedSerreMultiplicity_zero]
  simp only [(torZeroQuotientSpanSingletonEquiv f N).length_eq,
    (torOneQuotientSpanSingletonLinearEquiv hf (ModuleCat.of R N)).length_eq,
    pow_zero, pow_one, one_mul, neg_one_mul, zero_add, ← sub_eq_add_neg]
  rfl

private lemma ideal_smul_top_quotient_eq_map (I J : Ideal R) :
    I • (⊤ : Submodule R (R ⧸ J)) = Submodule.map J.mkQ I := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr y _ ↦ ?_) fun z ⟨p, hp, hpz⟩ ↦ ?_
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨r * p, Ideal.mul_mem_right p I hr, ?_⟩
    change Submodule.Quotient.mk (r * p) = r • Submodule.Quotient.mk p
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
  · rw [← hpz]
    have heq : p • (Submodule.Quotient.mk (1 : R) : R ⧸ J) = J.mkQ p := by
      change p • Submodule.Quotient.mk (1 : R) = Submodule.Quotient.mk p
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact heq ▸ Submodule.smul_mem_smul hp Submodule.mem_top

private lemma ideal_smul_top_quotient_self_eq_bot (I : Ideal R) :
    I • (⊤ : Submodule R (R ⧸ I)) = ⊥ := by
  rw [eq_bot_iff, ideal_smul_top_quotient_eq_map]
  rintro _ ⟨p, hp, rfl⟩; exact (Submodule.Quotient.mk_eq_zero I).mpr hp

/-- **Improper self-intersection cancellation**: `χ^R(R ⧸ (f), R ⧸ (f)) = 0` for regular `f : R`. -/
theorem serreIntersectionMultiplicity_quotient_span_singleton_self {f : R}
    (hf : IsSMulRegular R f) (hfin : IsFiniteLength R (R ⧸ Ideal.span {f})) :
    ∃ h : IsSerreTorAdmissible
        (ModuleCat.of R (R ⧸ Ideal.span {f})) (ModuleCat.of R (R ⧸ Ideal.span {f})),
      serreIntersectionMultiplicity h = 0 := by
  let Q := R ⧸ Ideal.span {f}
  have hker_top : LinearMap.ker (DistribSMul.toLinearMap R Q f) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_ker, DistribSMul.toLinearMap_apply, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
  let e₀ := Submodule.quotEquivOfEqBot _ (ideal_smul_top_quotient_self_eq_bot (Ideal.span {f}))
  let e₁ := LinearEquiv.ofTop _ hker_top
  have hfin₀ := e₀.symm.isFiniteLength hfin
  have hfin₁ := e₁.symm.isFiniteLength hfin
  exact ⟨isSerreTorAdmissible_quotient_span_singleton hf hfin₀ hfin₁, by
    rw [serreIntersectionMultiplicity_quotient_span_singleton hf hfin₀ hfin₁]
    exact sub_eq_zero.mpr <| congrArg Nat.cast <| ENat.natCast_inj.mp <|
      (WithTop.coe_untop _ _).trans <|
        (e₀.length_eq.trans e₁.length_eq.symm).trans (WithTop.coe_untop _ _).symm⟩

/-- Positive classical tensor colength `0 < ℓ_R((R ⧸ (f)) ⊗[R] (R ⧸ (f)))` when `¬ IsUnit f`. -/
theorem length_tensor_quotient_span_singleton_self_pos {f : R} (hfu : ¬ IsUnit f) :
    0 < Module.length R ((R ⧸ Ideal.span {f}) ⊗[R] (R ⧸ Ideal.span {f})) := by
  rw [(TensorProduct.quotTensorEquivQuotSMul (R ⧸ Ideal.span {f}) (Ideal.span {f})).length_eq,
    (Submodule.quotEquivOfEqBot _ (ideal_smul_top_quotient_self_eq_bot (Ideal.span {f}))).length_eq,
    Module.length_pos_iff, ← not_subsingleton_iff_nontrivial,
    Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
  exact hfu
end PrincipalDivisor

section ConcreteWitnesses
private lemma length_int_quotient_prime (p : ℕ) [Fact p.Prime] :
    Module.length ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) = 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact MulEquiv.isField (Field.toIsField (ZMod p)) (Int.quotientSpanNatEquivZMod p).toMulEquiv
  have : IsSimpleModule ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) := isSimpleModule_iff_isCoatom.mpr hmax.out
  exact Module.length_eq_one ℤ (ℤ ⧸ Ideal.span {(p : ℤ)})

private lemma isSMulRegular_int_prime (p : ℕ) [hp : Fact p.Prime] : IsSMulRegular ℤ (p : ℤ) :=
  mul_right_injective₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- **Disjoint prime divisors on `Spec ℤ`**: `χ^ℤ(ℤ ⧸ pℤ, ℤ ⧸ qℤ) = 0` for primes `p ≠ q`. -/
theorem serreIntersectionMultiplicity_int_quotient_distinct_primes (p q : ℕ)
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q) :
    ∃ h : IsSerreTorAdmissible
        (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(p : ℤ)})) (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(q : ℤ)})),
      serreIntersectionMultiplicity h = 0 := by
  let Qq := ℤ ⧸ Ideal.span {(q : ℤ)}
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := ((Nat.coprime_primes hp.out hq.out).mpr hne).isCoprime
  have : Subsingleton (Qq ⧸ (Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ Qq))) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]; intro y _
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y; obtain ⟨u, v, huv⟩ := hcop
    have heq : (p : ℤ) • (Submodule.Quotient.mk (u * a) : Qq) = Submodule.Quotient.mk a := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq,
        Ideal.mem_span_singleton]
      exact ⟨-v * a, by linear_combination a * huv⟩
    exact heq ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p : ℤ)) Submodule.mem_top
  have : Subsingleton (LinearMap.ker (DistribSMul.toLinearMap ℤ Qq (p : ℤ))) := by
    rw [Submodule.subsingleton_iff_eq_bot, eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_ker, DistribSMul.toLinearMap_apply, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hy
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Ideal.mem_span_singleton.mpr (hcop.symm.dvd_of_dvd_mul_left hy))
  have hfin₀ : IsFiniteLength ℤ (Qq ⧸ (Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ Qq))) :=
    IsFiniteLength.of_subsingleton
  have hfin₁ : IsFiniteLength ℤ (LinearMap.ker (DistribSMul.toLinearMap ℤ Qq (p : ℤ))) :=
    IsFiniteLength.of_subsingleton
  exact ⟨isSerreTorAdmissible_quotient_span_singleton (isSMulRegular_int_prime p) hfin₀ hfin₁, by
    have h0 : (Module.length ℤ (Qq ⧸ (Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ Qq)))).untop
        (Module.length_ne_top_iff.mpr hfin₀) = 0 :=
      ENat.natCast_inj.mp
        ((WithTop.coe_untop _ _).trans (Module.length_eq_zero.trans ENat.natCast_zero.symm))
    have h1 : (Module.length ℤ (LinearMap.ker (DistribSMul.toLinearMap ℤ Qq (p : ℤ)))).untop
        (Module.length_ne_top_iff.mpr hfin₁) = 0 :=
      ENat.natCast_inj.mp
        ((WithTop.coe_untop _ _).trans (Module.length_eq_zero.trans ENat.natCast_zero.symm))
    rw [serreIntersectionMultiplicity_quotient_span_singleton
      (isSMulRegular_int_prime p) hfin₀ hfin₁, h0, h1]; rfl⟩

/-- **Higher `Tor` vanishing for transverse coordinate axes in `𝔸²_k`**. -/
theorem isZero_Tor_succ_mvPolynomial_axes (k : Type u) [Field k] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} (MvPolynomial (Fin 2) k)) (n + 1)).obj
      (ModuleCat.of (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {MvPolynomial.X (R := k) (0 : Fin 2)}))).obj
      (ModuleCat.of (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {MvPolynomial.X (R := k) (1 : Fin 2)}))) := by
  let x : Fin 1 → MvPolynomial (Fin 2) k := fun _ ↦ MvPolynomial.X (R := k) (0 : Fin 2)
  have hrange : Set.range x = {MvPolynomial.X (R := k) (0 : Fin 2)} := by ext p; simp [x]
  have hxR : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) k) (List.ofFn x) := by
    simpa [x] using MvPolynomial.isWeaklyRegular_map_X (R := k) [(0 : Fin 2)] (by simp)
  have hxN : RingTheory.Sequence.IsWeaklyRegular
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {MvPolynomial.X (R := k) (1 : Fin 2)})
      (List.ofFn x) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    have h := MvPolynomial.isSMulRegular_quotient_span_X_image (R := k) {(1 : Fin 2)}
      (i := (0 : Fin 2)) (by decide)
    rwa [Set.image_singleton] at h
  rw [← hrange]; exact isZero_Tor_succ_quotient_span_of_isWeaklyRegular x hxR _ hxN n

/-- **Transverse coordinate axes in `𝔸²_k`**: `χ^R(R ⧸ (X₀), R ⧸ (X₁)) = 1 = ℓ_R(R ⧸ (X₀, X₁))`. -/
theorem serreIntersectionMultiplicity_mvPolynomial_axes (k : Type u) [Field k] :
    let R := MvPolynomial (Fin 2) k
    let M := ModuleCat.of R (R ⧸ Ideal.span {MvPolynomial.X (R := k) (0 : Fin 2)})
    let N := ModuleCat.of R (R ⧸ Ideal.span {MvPolynomial.X (R := k) (1 : Fin 2)})
    ∃ h : IsSerreTorAdmissible M N,
      serreIntersectionMultiplicity h = 1 ∧
        Module.length R (R ⧸ MvPolynomial.idealOfVars (Fin 2) k) = 1 := by
  intro R M N
  let I₀ : Ideal R := Ideal.span {MvPolynomial.X (R := k) 0}
  let I₁ : Ideal R := Ideal.span {MvPolynomial.X (R := k) 1}
  have hvars : I₁ ⊔ I₀ = MvPolynomial.idealOfVars (Fin 2) k := by
    dsimp [I₀, I₁, MvPolynomial.idealOfVars]; rw [← Ideal.span_union]; congr 1; ext f
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl); exacts [⟨1, rfl⟩, ⟨0, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  let equot := Submodule.quotEquivOfEq _ _ (ideal_smul_top_quotient_eq_map I₀ I₁) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup I₁ I₀ ≪≫ₗ Submodule.quotEquivOfEq _ _ hvars
  have hmax : (MvPolynomial.idealOfVars (Fin 2) k).IsMaximal := inferInstance
  have : IsSimpleModule R (R ⧸ MvPolynomial.idealOfVars (Fin 2) k) :=
    isSimpleModule_iff_isCoatom.mpr hmax.out
  have hlen_vars : Module.length R (R ⧸ MvPolynomial.idealOfVars (Fin 2) k) = 1 :=
    Module.length_eq_one R _
  have hlen_tensor : Module.length R ((R ⧸ I₀) ⊗[R] (R ⧸ I₁)) = 1 := by
    rw [(TensorProduct.quotTensorEquivQuotSMul (R ⧸ I₁) I₀).length_eq, equot.length_eq, hlen_vars]
  have hfin_tensor : IsFiniteLength R ((R ⧸ I₀) ⊗[R] (R ⧸ I₁)) := by
    rw [← Module.length_ne_top_iff, hlen_tensor]; decide
  have hB : IsSerreTorBoundedBy M N 1 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]
    exact isZero_Tor_succ_mvPolynomial_axes k m
  exact ⟨isSerreTorAdmissible_of_boundedBy_one hB hfin_tensor, by
    have h1 : (Module.length R (M ⊗[R] N)).untop (Module.length_ne_top_iff.mpr hfin_tensor) = 1 :=
      ENat.natCast_inj.mp
        ((WithTop.coe_untop _ _).trans (hlen_tensor.trans ENat.natCast_one.symm))
    rw [serreIntersectionMultiplicity_of_boundedBy_one hB hfin_tensor, h1, Nat.cast_one], hlen_vars⟩

/-- **Improper self-intersection separation over `ℤ`**:
`ℓ_ℤ((ℤ ⧸ pℤ) ⊗ (ℤ ⧸ pℤ)) = 1` while `χ^ℤ(ℤ ⧸ pℤ, ℤ ⧸ pℤ) = 0`. -/
theorem serreIntersectionMultiplicity_int_quotient_prime_self (p : ℕ) [Fact p.Prime] :
    let M := ℤ ⧸ Ideal.span {(p : ℤ)}
    Module.length ℤ (M ⊗[ℤ] M) = 1 ∧
      ∃ h : IsSerreTorAdmissible (ModuleCat.of ℤ M) (ModuleCat.of ℤ M),
        serreIntersectionMultiplicity h = 0 := by
  intro M
  have hlenM : Module.length ℤ M = 1 := length_int_quotient_prime p
  exact ⟨(TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {(p : ℤ)})).length_eq.trans <|
      (Submodule.quotEquivOfEqBot _
        (ideal_smul_top_quotient_self_eq_bot (Ideal.span {(p : ℤ)}))).length_eq.trans hlenM,
    serreIntersectionMultiplicity_quotient_span_singleton_self (isSMulRegular_int_prime p)
      (by rw [← Module.length_ne_top_iff, hlenM]; decide)⟩

/-- Non-vacuity and non-tautology witness on `[Nontrivial]` `ℤ`-modules. -/
theorem exists_nontrivial_serreTorAdmissible_and_not_admissible :
    (∃ M N : ModuleCat.{0} ℤ, Nontrivial M ∧ Nontrivial N ∧ IsSerreTorAdmissible M N) ∧
      (∃ M N : ModuleCat.{0} ℤ, Nontrivial M ∧ Nontrivial N ∧ ¬ IsSerreTorAdmissible M N) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, inferInstance, inferInstance, fun h ↦ ?_⟩
  · obtain ⟨_, h, _⟩ := serreIntersectionMultiplicity_int_quotient_prime_self 2
    have hnt : Nontrivial (ℤ ⧸ Ideal.span {((2 : ℕ) : ℤ)}) := by
      rw [← Module.length_pos_iff (R := ℤ), length_int_quotient_prime 2]; exact zero_lt_one
    exact ⟨ModuleCat.of ℤ _, ModuleCat.of ℤ _, hnt, hnt, h⟩
  · have hfin0 : IsFiniteLength ℤ ℤ :=
      ((torZeroEquiv (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)).trans
        (TensorProduct.lid ℤ ℤ)).isFiniteLength (h.isFiniteLength 0)
    have hlen := Module.length_eq_add_of_exact (LinearMap.toSpanSingleton ℤ ℤ ((2 : ℕ) : ℤ))
      (Ideal.span {((2 : ℕ) : ℤ)}).mkQ (fun a b hab ↦ isSMulRegular_int_prime 2 <| by
        change a • ((2 : ℕ) : ℤ) = b • ((2 : ℕ) : ℤ) at hab
        simpa [smul_eq_mul, mul_comm] using hab)
      (Submodule.mkQ_surjective _)
      (by rw [LinearMap.exact_iff, LinearMap.range_toSpanSingleton, Submodule.ker_mkQ])
    rw [length_int_quotient_prime 2] at hlen
    have hnat : (Module.length ℤ ℤ).untop (Module.length_ne_top_iff.mpr hfin0) =
        (Module.length ℤ ℤ).untop (Module.length_ne_top_iff.mpr hfin0) + 1 :=
      ENat.natCast_inj.mp <| by
        rw [Nat.cast_add, Nat.cast_one]
        exact (WithTop.coe_untop _ _).trans
          (hlen.trans (congrArg (· + 1) (WithTop.coe_untop _ _).symm))
    omega
end ConcreteWitnesses
end ModuleCat
