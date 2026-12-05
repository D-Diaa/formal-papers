module

public import PaperLib.Algebra.Bialgebra.PrimitiveEmbedding
public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Algebra.HopfAlgebra.ConnectedFiltered
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure

/-!
# The Cartier–Milnor–Moore Theorem and Eulerian Idempotent

Establishes the Cartier–Milnor–Moore theorem for Takeuchi conilpotent cocommutative bialgebras
over characteristic-zero fields via `Bialgebra.injective_symmPrimMap` and the Eulerian
idempotent $\log^\star(\mathrm{id})$.

## Main declarations

- `Bialgebra.primitiveLiftBialgHom`, `Bialgebra.surjective_symmPrimMap_universalEnveloping`,
  `Bialgebra.injective_primitiveLiftBialgHom`: lift $U(\mathrm{Prim}(B)) \to B$ and injectivity.
- `Bialgebra.eulerianIdempotent`, `Bialgebra.isPrimitiveElem_eulerianIdempotent`: Eulerian
  idempotent $\log^\star(\mathrm{id})$ and cocommutative primitivity.
- `Bialgebra.cartierMilnorMooreEquiv`, `Bialgebra.cartierMilnorMooreHopfAntipode`,
  `Bialgebra.preimageGrade_eq_primSpanGrade`: $U(\mathrm{Prim}(B)) \simeqₐc[K] B$, antipode, and
  connected $\mathbb{N}$-graded characterization.
- `Bialgebra.polynomial_rat_cartierMilnorMoore_witness`,
  `Bialgebra.monoidAlgebra_zmodTwo_not_surjective_primitiveLiftBialgHom`,
  `Bialgebra.polynomial_zmodTwo_not_injective_primitiveLiftBialgHom`: sharpness witnesses.
-/

public section

open scoped TensorProduct
open Coalgebra WithConv

namespace Bialgebra

/-! ### 1. Canonical Bialgebra Lift from the Primitive Lie Subalgebra -/

section PrimitiveLift
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K B : Type*) [CommRing K] [Ring B] [Bialgebra K B]
/-- Canonical $K$-bialgebra morphism lifting `primitiveLieSubalgebra K B`. -/
noncomputable def primitiveLiftBialgHom :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) →ₐc[K] B :=
  BialgHom.ofAlgHom (UniversalEnvelopingAlgebra.lift K (primitiveLieSubalgebra K B).incl)
    (UniversalEnvelopingAlgebra.hom_ext K <| LieHom.ext fun x ↦ by
      simpa [TauCeti.UniversalEnvelopingAlgebra.counit_ι] using
        (mem_primitiveLieSubalgebra.mp x.2).counit_eq_zero)
    (UniversalEnvelopingAlgebra.hom_ext K <| LieHom.ext fun x ↦ by
      simp [(mem_primitiveLieSubalgebra.mp x.2).comul_eq_tmul_add_tmul, add_comm])

/-- Definitional unfolding of `Bialgebra.primitiveLiftBialgHom` as an `AlgHom`. -/
theorem primitiveLiftBialgHom_def : (primitiveLiftBialgHom K B :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) →ₐ[K] B) =
    UniversalEnvelopingAlgebra.lift K (primitiveLieSubalgebra K B).incl := (rfl)

/-- Underlying algebra homomorphism of `Bialgebra.primitiveLiftBialgHom`. -/
@[simp] theorem primitiveLiftBialgHom_toAlgHom : (primitiveLiftBialgHom K B :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) →ₐ[K] B) =
    UniversalEnvelopingAlgebra.lift K (primitiveLieSubalgebra K B).incl := (rfl)
variable {K B}
/-- Evaluation of `Bialgebra.primitiveLiftBialgHom K B`. -/
@[simp, grind =] theorem primitiveLiftBialgHom_apply
    (u : UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :
    primitiveLiftBialgHom K B u =
      UniversalEnvelopingAlgebra.lift K (primitiveLieSubalgebra K B).incl u := (rfl)

/-- `Bialgebra.primitiveLiftBialgHom` maps a Lie generator `ι K x` to `(x : B)`. -/
theorem primitiveLiftBialgHom_ι (x : primitiveLieSubalgebra K B) :
    primitiveLiftBialgHom K B (UniversalEnvelopingAlgebra.ι K x) = (x : B) :=
  UniversalEnvelopingAlgebra.lift_ι_apply K (primitiveLieSubalgebra K B).incl x

/-- Simp-normal form of `Bialgebra.primitiveLiftBialgHom_ι` on `mkAlgHom` generators. -/
theorem primitiveLiftBialgHom_ι' (x : primitiveLieSubalgebra K B) : primitiveLiftBialgHom K B
    (UniversalEnvelopingAlgebra.mkAlgHom K _ (TensorAlgebra.ι K x)) = (x : B) :=
  UniversalEnvelopingAlgebra.lift_ι_apply' K (primitiveLieSubalgebra K B).incl x
end PrimitiveLift

/-! ### 2. Symmetrization Surjectivity on $U(L)$ and Unconditional Injectivity -/

section UniversalEnvelopingSymmSurj
attribute [local instance 100] LieRing.ofAssociativeRing

section WordFilt
open UniversalEnvelopingAlgebra (ι)
variable {K L ιx : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
private def wordFilt (v : ιx → UniversalEnvelopingAlgebra K L) (n : ℕ) :
    Submodule K (UniversalEnvelopingAlgebra K L) :=
  Submodule.span K {u | ∃ l : List ιx, l.length ≤ n ∧ (l.map v).prod = u}

private lemma wordFilt_mono {v : ιx → UniversalEnvelopingAlgebra K L} {m n : ℕ} (hmn : m ≤ n) :
    wordFilt v m ≤ wordFilt v n := Submodule.span_mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl.trans hmn, h⟩

private lemma mul_mem_wordFilt {v : ιx → UniversalEnvelopingAlgebra K L} {p q : ℕ}
    {a b : UniversalEnvelopingAlgebra K L} (ha : a ∈ wordFilt v p) (hb : b ∈ wordFilt v q) :
    a * b ∈ wordFilt v (p + q) := by
  have h := Submodule.mul_mem_mul ha hb; rw [wordFilt, wordFilt, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h; rintro _ ⟨_, ⟨l₁, hl₁, rfl⟩, _, ⟨l₂, hl₂, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨l₁ ++ l₂, by simpa using Nat.add_le_add hl₁ hl₂, by simp⟩

private lemma ι_mem_wordFilt_one (b : Module.Basis ιx K L) (x : L) :
    ι K x ∈ wordFilt (fun i ↦ ι K (b i)) 1 := by
  have him := Submodule.mem_map_of_mem (r := x)
    (f := (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap)
    (b.span_eq.symm ▸ Submodule.mem_top); rw [Submodule.map_span, ← Set.range_comp] at him
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨[i], le_rfl, by simp⟩) him

private lemma prod_sub_perm_mem_wordFilt (b : Module.Basis ιx K L) :
    let v : ιx → UniversalEnvelopingAlgebra K L := fun i ↦ ι K (b i)
    ∀ {n : ℕ} {l₁ l₂ : List ιx}, l₁.length ≤ n + 1 → l₁.Perm l₂ →
      (l₁.map v).prod - (l₂.map v).prod ∈ wordFilt v n := by
  intro v n l₁ l₂ hlen hperm; induction hperm generalizing n with
  | nil => simp
  | trans h₁ _ ih₁ ih₂ =>
    simpa [sub_add_sub_cancel] using add_mem (ih₁ hlen) (ih₂ (h₁.length_eq ▸ hlen))
  | @cons x l₁ l₂ h ih =>
    rcases n with _ | m
    · obtain rfl : l₁ = [] := by simpa using hlen
      rw [List.nil_perm] at h; subst h; simp
    · simpa [Nat.add_comm 1 m, mul_sub] using mul_mem_wordFilt
        (Submodule.subset_span ⟨[x], le_rfl, by simp⟩ : v x ∈ wordFilt v 1)
        (ih (Nat.succ_le_succ_iff.1 hlen))
  | swap x y l =>
    have hm := mul_mem_wordFilt (by simpa only [v, ← LieRing.of_associative_ring_bracket,
        ← LieHom.map_lie] using ι_mem_wordFilt_one b ⁅b y, b x⁆ :
      v y * v x - v x * v y ∈ wordFilt v 1) (wordFilt_mono (m := l.length) (n := n - 1)
      (by simp at hlen; omega) (Submodule.subset_span ⟨l, le_rfl, rfl⟩))
    simpa [mul_assoc, sub_mul, show 1 + (n - 1) = n by simp at hlen; omega] using hm
end WordFilt

/-- `Bialgebra.symmPrimMap` on any $K$-basis of $L$ surjects onto $U(L)$ in char $0$. -/
theorem surjective_symmPrimMap_universalEnveloping {K L ι : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] (b : Module.Basis ι K L) : Function.Surjective
      (symmPrimMap (K := K) (fun i ↦ UniversalEnvelopingAlgebra.ι K (b i))) := by classical
  let v : ι → UniversalEnvelopingAlgebra K L := fun i ↦ UniversalEnvelopingAlgebra.ι K (b i)
  let R := LinearMap.range (symmPrimMap (K := K) v)
  have hfilt_le : ∀ n : ℕ, wordFilt v n ≤ R := fun n ↦ by
    induction n with
    | zero =>
      rw [wordFilt, Submodule.span_le]; rintro _ ⟨l, hl, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hl); exact ⟨1, by simp⟩
    | succ n ih =>
      rw [wordFilt, Submodule.span_le]; rintro u ⟨l, hl, rfl⟩
      have hsymm : symmListProd K v l ∈ R :=
        ⟨MvPolynomial.monomial (Multiset.toFinsupp (l : Multiset ι)) 1, by
          simp [symmPrimMap_monomial, symmMultisetProd_coe]⟩
      have hsum_id : (l.map v).prod = ((l.length.factorial : K)⁻¹) •
          ∑ _ : Equiv.Perm (Fin l.length), (l.map v).prod := by
        simp [Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, smul_smul,
          inv_mul_cancel₀ ((Nat.cast_ne_zero (R := K)).2 (Nat.factorial_ne_zero _))]
      have hdiff : (l.map v).prod - symmListProd K v l ∈ wordFilt v n := by
        rw [hsum_id, symmListProd_def, ← smul_sub, ← Finset.sum_sub_distrib]
        refine Submodule.smul_mem _ _ (sum_mem fun σ _ ↦ ?_)
        have hperm : (List.ofFn fun k : Fin l.length ↦ l[σ k]).Perm l := by
          simpa [List.ofFn_eq_map, Function.comp_def] using ((List.perm_ext_iff_of_nodup
            ((List.nodup_finRange _).map σ.injective) (List.nodup_finRange _)).2 fun i ↦
              ⟨fun _ ↦ List.mem_finRange i, fun _ ↦ List.mem_map.2 ⟨σ.symm i, by simp⟩⟩).map
            (l[·])
        exact (by rw [List.map_ofFn] : (List.ofFn fun k ↦ l[σ k]).map v = _) ▸
          prod_sub_perm_mem_wordFilt b hl hperm.symm
      exact sub_add_cancel ((l.map v).prod) (symmListProd K v l) ▸ add_mem (ih hdiff) hsymm
  intro u; suffices ∃ n, u ∈ wordFilt v n from this.elim fun _ hn ↦ hfilt_le _ hn
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x => exact ⟨1, ι_mem_wordFilt_one b x⟩
  | algebraMap r =>
    exact ⟨0, Algebra.algebraMap_eq_smul_one (A := UniversalEnvelopingAlgebra K L) r ▸
      Submodule.smul_mem _ r (Submodule.subset_span ⟨[], le_rfl, by simp⟩)⟩
  | add _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy; exact ⟨max p q,
      add_mem (wordFilt_mono (le_max_left _ _) hp) (wordFilt_mono (le_max_right _ _) hq)⟩
  | mul _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy; exact ⟨p + q, mul_mem_wordFilt hp hq⟩

private lemma map_symmPrimMap {K A B F ι : Type*} [Field K] [Ring A] [Ring B] [Algebra K A]
    [Algebra K B] [FunLike F A B] [AlgHomClass F K A B] (g : F) (v : ι → A)
    (p : MvPolynomial ι K) :
    g (symmPrimMap (K := K) v p) = symmPrimMap (K := K) (fun i ↦ g (v i)) p := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
  | monomial d _ =>
    obtain ⟨l, hl⟩ := Quotient.exists_rep d.toMultiset
    simp only [symmPrimMap_monomial, map_smul, ← show (l : Multiset ι) = _ from hl,
      symmMultisetProd_coe, symmListProd_def, map_sum, map_list_prod, List.map_ofFn]; rfl

/-- Over a char-$0$ field, `Bialgebra.primitiveLiftBialgHom K B` is unconditionally injective. -/
theorem injective_primitiveLiftBialgHom {K B : Type*} [Field K] [CharZero K] [Ring B]
    [Bialgebra K B] : Function.Injective (primitiveLiftBialgHom K B) := by
  let b := Module.Basis.ofVectorSpace K (primitiveLieSubalgebra K B)
  let f := symmPrimMap (K := K) (fun i ↦ UniversalEnvelopingAlgebra.ι K (b i))
  have hcomp_inj : Function.Injective (fun p ↦ primitiveLiftBialgHom K B (f p)) := by
    rw [show (fun p ↦ primitiveLiftBialgHom K B (f p)) = symmPrimMap (K := K) (fun i ↦
      (b i : B)) from funext fun p ↦ by rw [map_symmPrimMap]; simp only [primitiveLiftBialgHom_ι]]
    exact injective_symmPrimMap (fun i ↦ mem_primitiveLieSubalgebra.mp (b i).2)
      (b.linearIndependent.map' (primitiveLieSubalgebra K B).toSubmodule.subtype
        (Submodule.ker_subtype _))
  intro x y hxy; obtain ⟨p, rfl⟩ := surjective_symmPrimMap_universalEnveloping b x
  obtain ⟨q, rfl⟩ := surjective_symmPrimMap_universalEnveloping b y
  exact congrArg f (hcomp_inj hxy)
end UniversalEnvelopingSymmSurj

/-! ### 3. The Eulerian Idempotent and Cocommutative Primitivity -/

section EulerianDefs
variable {K B : Type*} [Field K] [Ring B] [Bialgebra K B]
private lemma eulerian_sum_congr_of_forall_ge [IsTakeuchiConilpotent K B] (b : B) {N : ℕ}
    (hN : ∀ m ≥ N, augEndConvPow K B m b = 0) :
    ∑ m ∈ Finset.Ico 1 (IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b).choose,
        ((-1 : K) ^ (m - 1) / (m : K)) • augEndConvPow K B m b =
      ∑ m ∈ Finset.Ico 1 N, ((-1 : K) ^ (m - 1) / (m : K)) • augEndConvPow K B m b := by
  let h₀ := IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b
  let g (m : ℕ) := ((-1 : K) ^ (m - 1) / (m : K)) • augEndConvPow K B m b
  have sub {A : ℕ} (hA : ∀ m ≥ A, augEndConvPow K B m b = 0) (hAM : A ≤ max h₀.choose N) :
      ∑ m ∈ Finset.Ico 1 A, g m = ∑ m ∈ Finset.Ico 1 (max h₀.choose N), g m :=
    Finset.sum_subset (Finset.Ico_subset_Ico_right hAM) fun m hm hnot ↦ by
      rw [Finset.mem_Ico] at hm hnot; simp [g, hA m (by omega)]
  exact (sub h₀.choose_spec (le_max_left _ _)).trans (sub hN (le_max_right _ _)).symm

variable (K B) in
/-- The Eulerian idempotent $\log^\star(\mathrm{id})$ on $B$. -/
noncomputable def eulerianIdempotent [IsTakeuchiConilpotent K B] : B →ₗ[K] B where
  toFun b := ∑ m ∈ Finset.Ico 1
      (IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b).choose,
    ((-1 : K) ^ (m - 1) / (m : K)) • augEndConvPow K B m b
  map_add' b₁ b₂ := by
    let h₁ := IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b₁
    let h₂ := IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b₂
    rw [eulerian_sum_congr_of_forall_ge (b₁ + b₂) (N := max h₁.choose h₂.choose) fun m hm ↦ by
        rw [map_add, h₁.choose_spec m ((le_max_left _ _).trans hm),
          h₂.choose_spec m ((le_max_right _ _).trans hm), add_zero],
      eulerian_sum_congr_of_forall_ge b₁ fun m hm ↦ h₁.choose_spec m ((le_max_left _ _).trans hm),
      eulerian_sum_congr_of_forall_ge b₂ fun m hm ↦
        h₂.choose_spec m ((le_max_right _ _).trans hm), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, smul_add]
  map_smul' r b := by
    let hb := IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b
    rw [RingHom.id_apply, eulerian_sum_congr_of_forall_ge (r • b) (N := hb.choose) fun m hm ↦ by
        rw [map_smul, hb.choose_spec m hm, smul_zero], Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_comm]

/-- Definitional unfolding of `Bialgebra.eulerianIdempotent` at $b \in B$. -/
theorem eulerianIdempotent_def [IsTakeuchiConilpotent K B] (b : B) : eulerianIdempotent K B b =
    ∑ m ∈ Finset.Ico 1 (IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b).choose,
      ((-1 : K) ^ (m - 1) / (m : K)) • augEndConvPow K B m b := (rfl)

/-- Evaluation of `Bialgebra.eulerianIdempotent` at any bound $N$ annihilating `augEndConvPow`. -/
theorem eulerianIdempotent_apply_of_forall_ge [IsTakeuchiConilpotent K B] (b : B) (N : ℕ)
    (hN : ∀ m ≥ N, augEndConvPow K B m b = 0) : eulerianIdempotent K B b =
      ∑ m ∈ Finset.Ico 1 N, ((-1 : K) ^ (m - 1) / (m : K)) • augEndConvPow K B m b :=
  eulerian_sum_congr_of_forall_ge b hN

/-- `Bialgebra.eulerianIdempotent` vanishes on `1 : B`. -/
@[simp] theorem eulerianIdempotent_one [IsTakeuchiConilpotent K B] :
    eulerianIdempotent K B 1 = 0 := by
  rw [eulerianIdempotent_apply_of_forall_ge 1 1 fun m hm ↦ by
    rw [← Nat.sub_add_cancel hm, augEndConvPow_succ_one]]; simp

/-- `Bialgebra.eulerianIdempotent` vanishes on scalars `algebraMap K B c`. -/
@[simp] theorem eulerianIdempotent_algebraMap [IsTakeuchiConilpotent K B] (c : K) :
    eulerianIdempotent K B (algebraMap K B c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, eulerianIdempotent_one, smul_zero]

/-- The counit of `Bialgebra.eulerianIdempotent K B b` is always `0`. -/
@[simp] theorem counit_eulerianIdempotent [IsTakeuchiConilpotent K B] (b : B) :
    Coalgebra.counit (R := K) (eulerianIdempotent K B b) = 0 := by
  obtain ⟨N, hN⟩ := IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) b
  rw [eulerianIdempotent_apply_of_forall_ge b N hN, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Ico.1 hm).1)
  have hx := congrArg (fun f : WithConv (B →ₗ[K] K) ↦ f b) (show
    (Bialgebra.counitAlgHom K B).convPostcomp ((toConv (augEnd K B)) ^ (k + 1)) = 0 by
    rw [map_pow, show (Bialgebra.counitAlgHom K B).convPostcomp (toConv (augEnd K B)) = 0 from by
      ext x; simp, zero_pow (Nat.succ_ne_zero k)])
  simp only [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Bialgebra.counitAlgHom_apply, ← augEndConvPow_def, ofConv_zero, LinearMap.zero_apply] at hx
  rw [map_smul, hx, smul_zero]

/-- `Bialgebra.eulerianIdempotent` fixes every primitive element of $B$. -/
theorem eulerianIdempotent_apply_of_isPrimitiveElem [IsTakeuchiConilpotent K B] {v : B}
    (hv : IsPrimitiveElem K v) : eulerianIdempotent K B v = v := by
  rw [eulerianIdempotent_apply_of_forall_ge v 2 fun m hm ↦ by
      rw [← Nat.sub_add_cancel (by omega : 2 ≤ m), augEndConvPow_succ, LinearMap.convMul_apply,
        hv.comul_eq_tmul_add_tmul]; simp [augEnd_apply, Bialgebra.counit_one],
    show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  simp [augEnd_eq_self_of_counit_eq_zero hv.counit_eq_zero]
end EulerianDefs

private noncomputable def logPoly (K : Type*) [Field K] (N : ℕ) : Polynomial K :=
  ∑ m ∈ Finset.Ico 1 N, ((-1 : K) ^ (m - 1) / (m : K)) • Polynomial.X ^ m

private lemma derivative_logPoly_mul_one_add_X (K : Type*) [Field K] [CharZero K] (N : ℕ) :
    (1 + Polynomial.X) * (logPoly K N).derivative = 1 - (-Polynomial.X) ^ (N - 1) := by
  rw [logPoly, map_sum, Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, Polynomial.derivative_X_pow, Polynomial.C_eq_algebraMap, ← Algebra.smul_def,
      smul_smul, Nat.add_sub_cancel_left, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]]
  induction (N - 1) with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ← neg_one_smul K Polynomial.X, smul_pow, smul_pow]
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_pow, map_neg, map_one]; ring

section BivariateLog
open MvPolynomial (X pderiv constantCoeff constantCoeff_eq support_mul mem_support_iff coeff_smul
  coeff_X_pow coeff_X_mul' coeff_pderiv pderiv_X_of_ne algHom_C as_sum monomial_fin_two)
private lemma pderiv_polynomial_aeval {K σ : Type*} [CommRing K] (i : σ)
    (q : MvPolynomial σ K) (p : Polynomial K) : pderiv i (Polynomial.aeval q p) =
      Polynomial.aeval q p.derivative * pderiv i q := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂, add_mul]
  | monomial n _ =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; rcases n with _ | m
    · simp
    · simp [Derivation.leibniz, (pderiv i).leibniz_pow]; ring

private lemma coeff_eq_zero_of_U_pow {K : Type*} [CommRing K] (m : ℕ) (d : Fin 2 →₀ ℕ)
    (hd : d 0 + d 1 < m) :
    ((X 0 + X 1 + X 0 * X 1 : MvPolynomial (Fin 2) K) ^ m).coeff d = 0 := by classical
  let U : MvPolynomial (Fin 2) K := X 0 + X 1 + X 0 * X 1
  have hsupp : ∀ m : ℕ, ∀ e ∈ (U ^ m).support, m ≤ e 0 + e 1 := fun m ↦ by
    induction m with
    | zero => intro _ _; omega
    | succ m ih =>
      intro e he; rw [pow_succ] at he
      rcases Finset.mem_add.1 (support_mul _ _ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
      have hm₂ : 1 ≤ e₂ 0 + e₂ 1 := by_contra fun h0 ↦ by
        have : e₂ = 0 := by ext i; fin_cases i <;> simp <;> omega
        subst this; exact (mem_support_iff.1 he₂) (by simp [U] : U.constantCoeff = 0)
      have := ih e₁ he₁; simp only [Finsupp.add_apply]; omega
  exact not_not.1 fun hc ↦ absurd (hsupp m d (mem_support_iff.2 hc)) (by omega)

private lemma logPoly_bivariate_coeff_eq_zero {K : Type*} [Field K] [CharZero K] {N : ℕ}
    (hN : 1 ≤ N) (d : Fin 2 →₀ ℕ) (hd0 : d 0 < N) (hd1 : d 1 < N) :
    (Polynomial.aeval (X 0 + X 1 + X 0 * X 1 : MvPolynomial (Fin 2) K) (logPoly K (2 * N)) -
      Polynomial.aeval (X 0) (logPoly K N) - Polynomial.aeval (X 1) (logPoly K N)).coeff d =
      0 := by classical
  let U : MvPolynomial (Fin 2) K := X 0 + X 1 + X 0 * X 1
  let Pdiff := Polynomial.aeval U (logPoly K (2 * N)) -
    Polynomial.aeval (X 0) (logPoly K N) - Polynomial.aeval (X 1) (logPoly K N)
  have haeval0 (q : MvPolynomial (Fin 2) K) (hq : q.constantCoeff = 0) (M : ℕ) :
      (Polynomial.aeval q (logPoly K M)).constantCoeff = 0 := by
    rw [logPoly, map_sum, map_sum]; exact Finset.sum_eq_zero fun m hm ↦ by
      simp [Algebra.smul_def, hq, Nat.ne_of_gt (Finset.mem_Ico.1 hm).1]
  have hderiv_step (i : Fin 2) (q : MvPolynomial (Fin 2) K) (M : ℕ)
      (hq : (1 + X i) * pderiv i q = 1 + q) :
      (1 + X i) * pderiv i (Polynomial.aeval q (logPoly K M)) = 1 - (-q) ^ (M - 1) := by
    rw [pderiv_polynomial_aeval, mul_left_comm, hq, show (1 : MvPolynomial (Fin 2) K) + q =
      Polynomial.aeval q (1 + Polynomial.X : Polynomial K) by simp, ← map_mul,
      mul_comm (logPoly K M).derivative, derivative_logPoly_mul_one_add_X K M]; simp
  have hderiv_diff (i : Fin 2) :
      (1 + X i) * pderiv i Pdiff = (-X i) ^ (N - 1) - (-U) ^ (2 * N - 1) := by
    fin_cases i <;> dsimp <;> dsimp only [Pdiff] <;> rw [map_sub, map_sub, mul_sub, mul_sub,
      hderiv_step _ U (2 * N) (by simp [U, Derivation.leibniz]; ring)] <;>
      [rw [hderiv_step 0 _ N (by simp), pderiv_polynomial_aeval, pderiv_X_of_ne (by decide)];
       rw [pderiv_polynomial_aeval, pderiv_X_of_ne (by decide), hderiv_step 1 _ N (by simp)]] <;>
      ring
  have hstep (i : Fin 2) (e : Fin 2 →₀ ℕ) (he : e i < N - 1) (he0 : Pdiff.coeff e = 0)
      (hU : (U ^ (2 * N - 1)).coeff e = 0) : Pdiff.coeff (e + Finsupp.single i 1) = 0 := by
    have heq := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff e) (hderiv_diff i)
    rw [show ((-X i) ^ (N - 1) - (-U) ^ (2 * N - 1) : MvPolynomial (Fin 2) K).coeff e = 0 by
        rw [← neg_one_smul K (X i), smul_pow, ← neg_one_smul K U, smul_pow,
          AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_smul, coeff_smul,
          coeff_X_pow, ite_eq_right fun h ↦ by have := congrArg (· i) h; simp at this; omega,
          hU, smul_zero, smul_zero, sub_self],
      add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_X_mul',
      show (if i ∈ e.support then (pderiv i Pdiff).coeff (e - Finsupp.single i 1) else 0) = 0 by
        split_ifs with him <;> [rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2
          (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 him))), he0, zero_mul]; rfl],
      add_zero, coeff_pderiv] at heq
    exact (mul_eq_zero.1 heq).resolve_right (Nat.cast_add_one_ne_zero (e i))
  have ha0 : ∀ a < N, Pdiff.coeff (Finsupp.single 0 a) = 0 := fun a ha ↦ by
    induction a with
    | zero =>
      simp only [Finsupp.single_zero, ← constantCoeff_eq, Pdiff, map_sub,
        haeval0 U (by simp [U]) _, haeval0 (X 0) (by simp) _, haeval0 (X 1) (by simp) _, sub_self]
    | succ a ih =>
      rw [Finsupp.single_add]; exact hstep 0 _ (by simp; omega) (ih (by omega))
        (coeff_eq_zero_of_U_pow (2 * N - 1) _ (by simp; omega))
  have hall : ∀ b < N, Pdiff.coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 b) = 0 :=
    fun b hb ↦ by
      induction b with
      | zero => simpa using ha0 (d 0) hd0
      | succ b ih =>
        rw [Finsupp.single_add (1 : Fin 2) b 1, ← add_assoc]
        exact hstep 1 _ (by simp; omega) (ih (by omega))
          (coeff_eq_zero_of_U_pow (2 * N - 1) _ (by simp; omega))
  rw [show d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) by ext i; fin_cases i <;> simp]
  exact hall (d 1) hd1

variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Bialgebra K B]
open Algebra.TensorProduct (includeLeft includeRight includeLeft_apply includeRight_apply
  tmul_mul_tmul) in
open _root_.TensorProduct (map_tmul comm_tmul zero_tmul tmul_zero) in
/-- `Bialgebra.eulerianIdempotent K B b` is primitive when $B$ is cocomm and conilpotent. -/
theorem isPrimitiveElem_eulerianIdempotent [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B]
    (b : B) : IsPrimitiveElem K (eulerianIdempotent K B b) := by classical
  refine isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr ?_
  let iL : B →ₐ[K] B ⊗[K] B := includeLeft; let iR : B →ₐ[K] B ⊗[K] B := includeRight
  let L₀ := iL.convPostcomp (toConv (augEnd K B)); let R₀ := iR.convPostcomp (toConv (augEnd K B))
  have hLR_pow (i j : ℕ) (x : B) : (L₀ ^ i * R₀ ^ j) x = _root_.TensorProduct.map
      (augEndConvPow K B i) (augEndConvPow K B j) (Coalgebra.comul (R := K) x) := by
    rw [LinearMap.convMul_apply, ← map_pow iL.convPostcomp, ← map_pow iR.convPostcomp]
    let 𝓡 := Coalgebra.Repr.arbitrary K x; simp only [← 𝓡.eq, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_tmul, LinearMap.mul'_apply,
      AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply, iL, iR,
      includeLeft_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul]; rfl
  have hcomm_LR : Commute L₀ R₀ := by
    rw [Commute, SemiconjBy]; ext x; have h1 := hLR_pow 1 1 x
    simp only [pow_one, augEndConvPow_one] at h1; rw [h1, LinearMap.convMul_apply]
    conv_lhs => rw [← Coalgebra.comm_comul (R := K) x]
    let 𝓡 := Coalgebra.Repr.arbitrary K x; simp only [← 𝓡.eq, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [comm_tmul, R₀, L₀, iR, iL, tmul_mul_tmul]
  have hcomm_v (i j : Fin 2) : Commute (![L₀, R₀] i) (![L₀, R₀] j) := by
    fin_cases i <;> fin_cases j <;> simp [hcomm_LR, hcomm_LR.symm]
  have hid : toConv (LinearMap.id : B →ₗ[K] B) = 1 + toConv (augEnd K B) := by ext x; simp
  have hcomul_aug : (Bialgebra.comulAlgHom K B).convPostcomp (toConv (augEnd K B)) =
      L₀ + R₀ + L₀ * R₀ := add_left_cancel (a := (1 : WithConv (B →ₗ[K] B ⊗[K] B))) <| by
    have hi (g : B →ₐ[K] B ⊗[K] B) :
        toConv g.toLinearMap = 1 + g.convPostcomp (toConv (augEnd K B)) := by
      rw [← map_one g.convPostcomp, ← map_add, ← hid]; rfl
    have h1 := TauCeti.Coalgebra.comul_eq_convMul_includeLeft_includeRight (R := K) (C := B)
    rw [← show (Bialgebra.comulAlgHom K B).convPostcomp (toConv LinearMap.id) = toConv
      (Coalgebra.comul (R := K)) from by ext x; simp, hid, map_add, map_one] at h1
    rw [h1, hi iL, hi iR]; simp only [add_mul, mul_add, one_mul, mul_one, add_assoc]; rfl
  let 𝓡 := Coalgebra.Repr.arbitrary K b
  let fn (x : B) := (IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) x).choose
  let N := max 1 (max (fn b) (max (𝓡.index.sup (fn ∘ 𝓡.left)) (𝓡.index.sup (fn ∘ 𝓡.right))))
  have hnil (x : B) (hx : fn x ≤ N) : ∀ m ≥ N, augEndConvPow K B m x = 0 := fun m hm ↦
    (IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) x).choose_spec m (hx.trans hm)
  let φ := symmPrimAlgHom (K := K) ![L₀, R₀] hcomm_v
  let U : MvPolynomial (Fin 2) K := X 0 + X 1 + X 0 * X 1
  have heval (M : ℕ) (hM : N ≤ M) (g : B →ₐ[K] B ⊗[K] B) (q : MvPolynomial (Fin 2) K)
      (hq : g.convPostcomp (toConv (augEnd K B)) = φ q) :
      g (eulerianIdempotent K B b) = (φ (Polynomial.aeval q (logPoly K M))) b := by
    rw [eulerianIdempotent_apply_of_forall_ge b M fun m hm ↦ hnil b
      (by dsimp only [N]; omega) m (hM.trans hm), map_sum]
    simp only [logPoly, map_sum, map_smul, map_pow, Polynomial.aeval_X, ofConv_sum, ofConv_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (_ • ·) ?_
    simpa only [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ← augEndConvPow_def] using congrArg (fun f : WithConv (B →ₗ[K] B ⊗[K] B) ↦ f.ofConv b)
      (by rw [map_pow, hq] : g.convPostcomp ((toConv (augEnd K B)) ^ m) = (φ q) ^ m)
  let Pdiff := Polynomial.aeval U (logPoly K (2 * N)) -
    Polynomial.aeval (X 0) (logPoly K N) - Polynomial.aeval (X 1) (logPoly K N)
  have hPdiff_zero : (φ Pdiff) b = 0 := by
    rw [as_sum Pdiff, map_sum, ofConv_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hge : N ≤ d 0 ∨ N ≤ d 1 := by_contra fun hnot ↦ by
      push Not at hnot; exact (mem_support_iff.1 hd)
        (logPoly_bivariate_coeff_eq_zero (le_max_left _ _) d hnot.1 hnot.2)
    rw [monomial_fin_two, map_mul, map_mul, map_pow, map_pow, algHom_C, mul_assoc]
    simp only [φ, symmPrimAlgHom_apply, symmPrimMap_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← Algebra.smul_def, ofConv_smul, LinearMap.smul_apply, hLR_pow,
      ← 𝓡.eq, map_sum, map_tmul]
    rw [Finset.sum_eq_zero fun k hk ↦ ?_, smul_zero]; rcases hge with h | h
    · rw [hnil _ (by have := Finset.le_sup (f := fn ∘ 𝓡.left) hk; dsimp [N] at *; omega)
        (d 0) h, zero_tmul]
    · rw [hnil _ (by have := Finset.le_sup (f := fn ∘ 𝓡.right) hk; dsimp [N] at *; omega)
        (d 1) h, tmul_zero]
  exact sub_eq_zero.1 <| by
    rw [← sub_sub]; change (Bialgebra.comulAlgHom K B) (eulerianIdempotent K B b) -
      iR (eulerianIdempotent K B b) - iL (eulerianIdempotent K B b) = 0
    rw [heval (2 * N) (by omega) _ U (by rw [hcomul_aug]; simp [φ, U, map_add, map_mul]),
      heval N le_rfl iR (X 1) (by simp [φ, R₀]), heval N le_rfl iL (X 0) (by simp [φ, L₀]),
      ← hPdiff_zero]; simp only [Pdiff, map_sub, ofConv_sub, LinearMap.sub_apply]; abel
end BivariateLog

section EulerianCocomm
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Bialgebra K B]
  [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B]
/-- Every value of `Bialgebra.eulerianIdempotent` lies in `Bialgebra.primitiveLieSubalgebra`. -/
theorem mem_primitive_eulerianIdempotent (b : B) :
    eulerianIdempotent K B b ∈ primitiveLieSubalgebra K B :=
  mem_primitiveLieSubalgebra.mpr (isPrimitiveElem_eulerianIdempotent b)

/-- `Bialgebra.eulerianIdempotent` is pointwise idempotent when $B$ is cocommutative. -/
@[simp] theorem eulerianIdempotent_idem (b : B) :
    eulerianIdempotent K B (eulerianIdempotent K B b) = eulerianIdempotent K B b :=
  eulerianIdempotent_apply_of_isPrimitiveElem (isPrimitiveElem_eulerianIdempotent b)

/-- `Bialgebra.eulerianIdempotent` is idempotent under composition when $B$ is cocommutative. -/
theorem eulerianIdempotent_comp_eulerianIdempotent :
    eulerianIdempotent K B ∘ₗ eulerianIdempotent K B = eulerianIdempotent K B :=
  LinearMap.ext eulerianIdempotent_idem

/-- Primitive elements are the fixed points of `Bialgebra.eulerianIdempotent` when cocomm. -/
theorem mem_primitiveLieSubalgebra_iff_eulerianIdempotent_eq (b : B) :
    b ∈ primitiveLieSubalgebra K B ↔ eulerianIdempotent K B b = b :=
  ⟨fun hb ↦ eulerianIdempotent_apply_of_isPrimitiveElem (mem_primitiveLieSubalgebra.mp hb),
   fun heq ↦ heq ▸ mem_primitive_eulerianIdempotent b⟩
end EulerianCocomm

/-! ### 4. Surjectivity, the Cartier–Milnor–Moore Equivalence, and Antipode Compatibility -/

section ExpLog
open Polynomial (X eval comp derivative coeff_zero_eq_eval_zero eval_comp eval_finsetSum
  derivative_X_pow derivative_comp sub_comp smul_comp X_pow_comp X_pow_dvd_iff coeff_sub coeff_add
  coeff_one coeff_X_zero coeff_derivative coeff_X_mul derivative_one algebraMap_eq C_eq_algebraMap
  aeval_X aeval_algHom_apply aeval_comp)

private noncomputable def expPoly (K : Type*) [Field K] (N : ℕ) : Polynomial K :=
  ∑ k ∈ Finset.range N, ((k.factorial : K)⁻¹) • X ^ k

private lemma derivative_expPoly (K : Type*) [Field K] [CharZero K] {N : ℕ} (hN : 1 ≤ N) :
    (expPoly K N).derivative = expPoly K N - (((N - 1).factorial : K)⁻¹) • X ^ (N - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN; simp only [Nat.add_sub_cancel]
  conv_lhs => unfold expPoly; rw [map_sum, Finset.sum_range_succ']
  conv_rhs => unfold expPoly; rw [Finset.sum_range_succ, add_sub_cancel_right]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, derivative_one,
    add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, derivative_X_pow, Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, C_eq_algebraMap, ← Algebra.smul_def,
    smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k), one_mul]

private lemma expPoly_comp_logPoly_coeff_eq {K : Type*} [Field K] [CharZero K] {N : ℕ}
    (hN : 2 ≤ N) : ∀ k < N, ((expPoly K N).comp (logPoly K N) - (1 + X)).coeff k = 0 := by
  let Q : Polynomial K := (expPoly K N).comp (logPoly K N); let R := Q - (1 + X)
  have hQ0 : Q.coeff 0 = 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [coeff_zero_eq_eval_zero, eval_comp, show (logPoly K N).eval 0 = 0 from by
        rw [logPoly, eval_finsetSum]; exact Finset.sum_eq_zero fun _ hm ↦ by
          simp [Nat.ne_of_gt (Finset.mem_Ico.1 hm).1],
      show (expPoly K N).eval 0 = 1 from by
        rw [expPoly, hm, eval_finsetSum, Finset.sum_range_succ']; simp [Finset.sum_eq_zero]]
  have hvan (j : ℕ) (hj : j < N - 1) : ((1 + X) * R.derivative - R).coeff j = 0 := by
    have hX : X ^ (N - 1) ∣ logPoly K N ^ (N - 1) :=
      pow_dvd_pow_of_dvd (Finset.dvd_sum fun _ hm ↦ by
        rw [Algebra.smul_def, algebraMap_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by rw [Finset.mem_Ico] at hm; omega)) _) _
    have hmul := congrArg ((1 + X) * ·) (derivative_comp (expPoly K N) (logPoly K N))
    rw [derivative_expPoly K (by omega : 1 ≤ N), sub_comp, smul_comp, X_pow_comp, mul_sub,
      mul_sub, ← mul_assoc, derivative_logPoly_mul_one_add_X K N, ← mul_assoc,
      derivative_logPoly_mul_one_add_X K N] at hmul
    rw [show (1 + X) * R.derivative - R = -Q * (-X) ^ (N - 1) -
        (((N - 1).factorial : K)⁻¹) • (logPoly K N ^ (N - 1) * (1 - (-X) ^ (N - 1))) by
      rw [show (1 + X) * R.derivative - R = (1 + X) * Q.derivative - Q by simp [R]; ring]
      dsimp only [Q]; rw [hmul]; simp only [Algebra.smul_def]; ring]
    refine (X_pow_dvd_iff.1 (dvd_sub (neg_pow (X : Polynomial K) (N - 1) ▸
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dvd_rfl _) _)
      (by rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hX _) _))) j hj
  intro k; induction k with
  | zero =>
    intro _; rw [coeff_sub, coeff_add, coeff_one, coeff_X_zero, add_zero]; exact sub_eq_zero.2 hQ0
  | succ k ih =>
    intro hk; have h0 := hvan k (by omega)
    have hXR : (X * R.derivative).coeff k = 0 := by rcases k with _ | j <;>
      [simp; rw [coeff_X_mul, coeff_derivative, ih (by omega), zero_mul]]
    rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative, hXR, add_zero, ih (by omega),
      sub_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right (Nat.cast_add_one_ne_zero k)

private lemma exists_ge_id_eq_sum_convPow_eulerian {K B : Type*} [Field K] [CharZero K]
    [Ring B] [Bialgebra K B] [IsTakeuchiConilpotent K B] (M : ℕ) (b : B) :
    ∃ N ≥ max 2 M, b = ∑ m ∈ Finset.range N,
      ((m.factorial : K)⁻¹) • ((toConv (eulerianIdempotent K B)) ^ m) b := by classical
  obtain ⟨D, hDfin, hbD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) (C := B) b
  obtain ⟨_, hsfin, hspan⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp hDfin)
  let fn (x : B) := (IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) x).choose
  let N := max (max 2 M) (hsfin.toFinset.sup fn)
  have hD_nil : ∀ m ≥ N, ∀ x ∈ D, augEndConvPow K B m x = 0 := fun m hm x hxD ↦
    LinearMap.mem_ker.1 <| Submodule.span_le.2 (fun y hy ↦
      (IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero (R := K) y).choose_spec m
        (((Finset.le_sup (f := fn) (Finset.mem_coe.1 hy)).trans (le_max_right _ _)).trans hm))
      (by simpa [hsfin.coe_toFinset, hspan] using hxD)
  let : Coalgebra K D.toSubmodule := D.coalgebra
  let inclD : D.toSubmodule →ₗc[K] B := ⟨D.toSubmodule.subtype, by ext; simp, by ext; simp⟩
  let u := inclD.convPrecomp (toConv (augEnd K B))
  have huN : u ^ N = 0 := by rw [← map_pow]; ext x; exact hD_nil N le_rfl x.1 x.2
  have hinc_eul : inclD.convPrecomp (toConv (eulerianIdempotent K B)) =
      Polynomial.aeval u (logPoly K N) := by
    ext x; unfold logPoly; simp only [CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
      CoalgHom.coe_linearMapOfClass, map_sum, map_smul, map_pow, aeval_X, ofConv_sum,
      ofConv_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine (eulerianIdempotent_apply_of_forall_ge x.1 N fun m hm ↦ hD_nil m hm x.1 x.2).trans
      (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [← map_pow, CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
      CoalgHom.coe_linearMapOfClass, ← augEndConvPow_def]; rfl
  obtain ⟨Q, hQ⟩ := X_pow_dvd_iff.2 (expPoly_comp_logPoly_coeff_eq (K := K)
    ((le_max_left 2 M).trans (le_max_left _ _)))
  have h0 : Polynomial.aeval u ((expPoly K N).comp (logPoly K N) - (1 + X)) = 0 := by
    rw [hQ, map_mul, map_pow, aeval_X, huN, zero_mul]
  rw [map_sub, map_add, map_one, aeval_X, sub_eq_zero, aeval_comp, ← hinc_eul] at h0
  have hb' := congrArg (fun f : WithConv (D.toSubmodule →ₗ[K] B) ↦ f.ofConv ⟨b, hbD⟩) (show
    inclD.convPrecomp (toConv LinearMap.id) = inclD.convPrecomp
      (∑ m ∈ Finset.range N, ((m.factorial : K)⁻¹) • (toConv (eulerianIdempotent K B)) ^ m) by
    rw [show toConv (LinearMap.id : B →ₗ[K] B) = 1 + toConv (augEnd K B) by
      ext x; simp [augEnd_apply], map_add, map_one, ← h0, aeval_algHom_apply]
    congr 1; unfold expPoly; simp only [map_sum, map_smul, map_pow, aeval_X])
  simp only [CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
    CoalgHom.coe_linearMapOfClass, LinearMap.id_apply, ofConv_sum, ofConv_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at hb'
  exact ⟨N, le_max_left _ _, hb'⟩
end ExpLog

section CMMSurjEquiv
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Bialgebra K B]
private lemma convPow_eulerianIdempotent_mem_range [IsTakeuchiConilpotent K B]
    [Coalgebra.IsCocomm K B] : ∀ (k : ℕ) (x : B), ((toConv (eulerianIdempotent K B)) ^ k) x ∈
      (primitiveLiftBialgHom K B :
        UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) →ₐ[K] B).range
  | 0, _ => by rw [pow_zero]; exact Subalgebra.algebraMap_mem _ _
  | k + 1, x => by
    rw [pow_succ', LinearMap.convMul_apply]
    let 𝓡 := Coalgebra.Repr.arbitrary K x; rw [← 𝓡.eq, map_sum, map_sum]
    refine sum_mem fun i _ ↦ ?_; simp only [_root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact mul_mem ⟨UniversalEnvelopingAlgebra.ι K ⟨eulerianIdempotent K B (𝓡.left i),
      mem_primitive_eulerianIdempotent _⟩, primitiveLiftBialgHom_ι _⟩
      (convPow_eulerianIdempotent_mem_range k (𝓡.right i))

/-- **Cartier–Milnor–Moore surjectivity**: `primitiveLiftBialgHom` is surjective. -/
theorem surjective_primitiveLiftBialgHom_of_isCocomm [IsTakeuchiConilpotent K B]
    [Coalgebra.IsCocomm K B] : Function.Surjective (primitiveLiftBialgHom K B) := fun b ↦ by
  obtain ⟨N, _, hb_eq⟩ := exists_ge_id_eq_sum_convPow_eulerian (K := K) 2 b
  change b ∈ (primitiveLiftBialgHom K B :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) →ₐ[K] B).range
  exact hb_eq ▸ sum_mem fun k _ ↦
    Subalgebra.smul_mem _ (convPow_eulerianIdempotent_mem_range k b) _

/-- **Cartier–Milnor–Moore bijectivity**: `Bialgebra.primitiveLiftBialgHom K B` is bijective. -/
theorem bijective_primitiveLiftBialgHom [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B] :
    Function.Bijective (primitiveLiftBialgHom K B) :=
  ⟨injective_primitiveLiftBialgHom, surjective_primitiveLiftBialgHom_of_isCocomm⟩

variable (K B) in
/-- **Cartier–Milnor–Moore theorem**: isomorphism $U(\mathrm{Prim}(B)) \simeqₐc[K] B$. -/
noncomputable def cartierMilnorMooreEquiv [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B] :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) ≃ₐc[K] B :=
  BialgEquiv.ofBijective (primitiveLiftBialgHom K B) bijective_primitiveLiftBialgHom
section CMMEquivAPI
variable [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B]
/-- Definitional unfolding of `Bialgebra.cartierMilnorMooreEquiv` as a `BialgHom`. -/
theorem cartierMilnorMooreEquiv_def : (cartierMilnorMooreEquiv K B :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) →ₐc[K] B) =
    primitiveLiftBialgHom K B := (rfl)

/-- Underlying bialgebra morphism of `Bialgebra.cartierMilnorMooreEquiv`. -/
@[simp] theorem cartierMilnorMooreEquiv_toBialgHom : (cartierMilnorMooreEquiv K B :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) →ₐc[K] B) =
    primitiveLiftBialgHom K B := (rfl)

/-- Forward evaluation of `Bialgebra.cartierMilnorMooreEquiv`. -/
@[simp, grind =] theorem cartierMilnorMooreEquiv_apply
    (u : UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :
    cartierMilnorMooreEquiv K B u = primitiveLiftBialgHom K B u := (rfl)

/-- `Bialgebra.cartierMilnorMooreEquiv` maps a Lie generator `ι K x` to `(x : B)`. -/
theorem cartierMilnorMooreEquiv_ι (x : primitiveLieSubalgebra K B) :
    cartierMilnorMooreEquiv K B (UniversalEnvelopingAlgebra.ι K x) = (x : B) :=
  primitiveLiftBialgHom_ι x

/-- Simp-normal form of `Bialgebra.cartierMilnorMooreEquiv_ι` on `mkAlgHom` generators. -/
theorem cartierMilnorMooreEquiv_ι' (x : primitiveLieSubalgebra K B) : cartierMilnorMooreEquiv K B
    (UniversalEnvelopingAlgebra.mkAlgHom K _ (TensorAlgebra.ι K x)) = (x : B) :=
  primitiveLiftBialgHom_ι' x

/-- The inverse of `Bialgebra.cartierMilnorMooreEquiv` sends `(x : B)` to `ι K x`. -/
@[simp] theorem cartierMilnorMooreEquiv_symm_apply_primitive (x : primitiveLieSubalgebra K B) :
    (cartierMilnorMooreEquiv K B).symm (x : B) = UniversalEnvelopingAlgebra.ι K x := by
  rw [← cartierMilnorMooreEquiv_ι x, (cartierMilnorMooreEquiv K B).symm_apply_apply]
end CMMEquivAPI
end CMMSurjEquiv

section HopfAntipode
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [HopfAlgebra K B]
  [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B]
/-- `Bialgebra.cartierMilnorMooreEquiv` intertwines `HopfAlgebra.antipode`. -/
theorem cartierMilnorMooreEquiv_map_antipode
    (u : UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :
    cartierMilnorMooreEquiv K B (HopfAlgebra.antipode K u) =
      HopfAlgebra.antipode K (cartierMilnorMooreEquiv K B u) :=
  BialgHomClass.map_antipode (cartierMilnorMooreEquiv K B) u

/-- `Bialgebra.cartierMilnorMooreEquiv` intertwines `UniversalEnvelopingAlgebra.antipode`. -/
theorem cartierMilnorMooreHopfAntipode
    (u : UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :
    cartierMilnorMooreEquiv K B (UniversalEnvelopingAlgebra.antipode K u) =
      HopfAlgebra.antipode K (cartierMilnorMooreEquiv K B u) :=
  BialgHomClass.map_antipode (cartierMilnorMooreEquiv K B) u

/-- Inverse of `Bialgebra.cartierMilnorMooreEquiv` intertwines the Hopf antipodes. -/
theorem cartierMilnorMooreEquiv_symm_map_antipode (b : B) :
    (cartierMilnorMooreEquiv K B).symm (HopfAlgebra.antipode K b) =
      UniversalEnvelopingAlgebra.antipode K ((cartierMilnorMooreEquiv K B).symm b) :=
  BialgHomClass.map_antipode (cartierMilnorMooreEquiv K B).symm b
end HopfAntipode
/-- `Bialgebra.cartierMilnorMooreEquiv` intertwines `takeuchiAntipode`. -/
theorem cartierMilnorMooreEquiv_map_takeuchiAntipode {K B : Type*} [Field K] [CharZero K]
    [Ring B] [Bialgebra K B] [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B]
    (u : UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :
    cartierMilnorMooreEquiv K B (UniversalEnvelopingAlgebra.antipode K u) =
      takeuchiAntipode K B (cartierMilnorMooreEquiv K B u) :=
  let _ : HopfAlgebra K B := hopfAlgebraOfTakeuchiConilpotent K B
  cartierMilnorMooreHopfAntipode u

/-! ### 5. Connected $\mathbb{N}$-Graded Characterization and Preimage Grading -/

section ConnectedGradedCharacterization
attribute [local instance 100] LieRing.ofAssociativeRing
open IsConnectedGraded (grade_zero_le_range counit_eq_zero_of_mem_pos comul_mem_antidiagonal)
open _root_.TensorProduct (map_tmul)

section GradedBase
variable {K B : Type*} [CommRing K] [Ring B] [Bialgebra K B]
private lemma sum_submodule_le_iff' {ι M : Type*} [AddCommMonoid M] [Module K M]
    {s : Finset ι} {f : ι → Submodule K M} {N : Submodule K M} :
    ∑ i ∈ s, f i ≤ N ↔ ∀ i ∈ s, f i ≤ N := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup, sup_le_iff, ih, Finset.forall_mem_insert]

private lemma map_comul_mem_of_isConnectedGraded {M : Type*} [AddCommMonoid M] [Module K M]
    (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ] [IsConnectedGraded K ℬ] {n : ℕ} {x : B}
    (hx : x ∈ ℬ n) (f : B ⊗[K] B →ₗ[K] M) (S : Submodule K M)
    (hf : ∀ i j, i + j = n → ∀ u ∈ ℬ i, ∀ v ∈ ℬ j, f (u ⊗ₜ[K] v) ∈ S) :
    f (Coalgebra.comul (R := K) x) ∈ S := by
  rw [← Submodule.mem_comap]
  refine (sum_submodule_le_iff'.mpr fun ij hij ↦ ?_) (comul_mem_antidiagonal (ℬ := ℬ) hx)
  rintro _ ⟨t, rfl⟩; rw [Submodule.mem_comap]
  induction t using _root_.TensorProduct.inductionOn with
  | tmul u v => exact hf ij.1 ij.2 (Finset.mem_antidiagonal.1 hij) u.1 u.2 v.1 v.2
  | add _ _ h₁ h₂ => simp only [map_add]; exact add_mem h₁ h₂

private lemma augEnd_mem_grade (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] {n : ℕ} {x : B} (hx : x ∈ ℬ n) : augEnd K B x ∈ ℬ n := by
  rcases n with _ | n
  · obtain ⟨_, rfl⟩ := grade_zero_le_range (ℬ := ℬ) hx; simp
  · simpa [augEnd_apply, counit_eq_zero_of_mem_pos (ℬ := ℬ) (Nat.succ_pos n) hx] using hx

/-- Every `Bialgebra.augEndConvPow K B m` preserves homogeneous components `ℬ n`. -/
theorem augEndConvPow_mem_grade (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] :
    ∀ (m : ℕ) {n : ℕ} {x : B}, x ∈ ℬ n → augEndConvPow K B m x ∈ ℬ n
  | 0, 0, _, _ => by
    rw [augEndConvPow_zero_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
  | 0, n + 1, x, hx => by
    rw [augEndConvPow_zero_apply]; simp [counit_eq_zero_of_mem_pos (ℬ := ℬ) (Nat.succ_pos n) hx]
  | m + 1, n, x, hx => by
    rw [augEndConvPow_succ, LinearMap.convMul_apply]
    refine map_comul_mem_of_isConnectedGraded ℬ hx (LinearMap.mul' K B ∘ₗ _root_.TensorProduct.map
      (augEnd K B) (augEndConvPow K B m)) (ℬ n) fun i j h _ hu _ hv ↦ ?_
    simpa only [LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply] using
      h ▸ SetLike.GradedMul.mul_mem (augEnd_mem_grade ℬ hu) (augEndConvPow_mem_grade ℬ m hv)

/-- Any primitive element in a connected $\mathbb{N}$-graded bialgebra has degree-`0` part `0`. -/
theorem decompose_zero_eq_zero_of_mem_primitiveLieSubalgebra (ℬ : ℕ → Submodule K B)
    [GradedAlgebra ℬ] [IsConnectedGraded K ℬ] {x : B} (hx : x ∈ primitiveLieSubalgebra K B) :
    (DirectSum.decompose ℬ x 0 : B) = 0 := by classical
  obtain ⟨r, hr⟩ := grade_zero_le_range (ℬ := ℬ) (DirectSum.decompose ℬ x 0).2
  have hc : Coalgebra.counit (R := K) x = 0 := (mem_primitiveLieSubalgebra.mp hx).counit_eq_zero
  conv_lhs at hc => rw [← DirectSum.sum_support_decompose ℬ x, map_sum]
  by_cases h0 : (0 : ℕ) ∈ (DirectSum.decompose ℬ x).support
  · rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ counit_eq_zero_of_mem_pos (ℬ := ℬ)
        (Nat.pos_of_ne_zero hk0) (DirectSum.decompose ℬ x k).2) (fun h ↦ (h h0).elim), ← hr]
      at hc; rw [← hr, show r = 0 by simpa using hc, map_zero]
  · simp [DFinsupp.notMem_support_iff.1 h0]

variable (K) in
/-- Preimage $\mathbb{N}$-grading on $U(\mathrm{Prim}(B))$ along `primitiveLiftBialgHom`. -/
noncomputable def preimageGrade (ℬ : ℕ → Submodule K B) (n : ℕ) :
    Submodule K (UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :=
  (ℬ n).comap (primitiveLiftBialgHom K B).toLinearMap

/-- Definitional unfolding of `Bialgebra.preimageGrade`. -/
theorem preimageGrade_def (ℬ : ℕ → Submodule K B) (n : ℕ) :
    preimageGrade K ℬ n = (ℬ n).comap (primitiveLiftBialgHom K B).toLinearMap := (rfl)

/-- Membership characterization of `Bialgebra.preimageGrade`. -/
@[simp, grind =] theorem mem_preimageGrade_iff (ℬ : ℕ → Submodule K B) (n : ℕ)
    (u : UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :
    u ∈ preimageGrade K ℬ n ↔ primitiveLiftBialgHom K B u ∈ ℬ n := Iff.rfl

/-- Every Lie generator `ι K x` with `(x : B) ∈ ℬ n` lies in `Bialgebra.preimageGrade K ℬ n`. -/
theorem ι_mem_preimageGrade (ℬ : ℕ → Submodule K B) {n : ℕ} {x : primitiveLieSubalgebra K B}
    (hx : (x : B) ∈ ℬ n) : UniversalEnvelopingAlgebra.ι K x ∈ preimageGrade K ℬ n := by
  rwa [mem_preimageGrade_iff, primitiveLiftBialgHom_ι]

variable (K) in
/-- Degree-$n$ submodule spanned by products of homogeneous primitive elements. -/
noncomputable def primSpanGrade (ℬ : ℕ → Submodule K B) (n : ℕ) :
    Submodule K (UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :=
  Submodule.span K {u | ∃ (k : ℕ) (p : Fin k → primitiveLieSubalgebra K B) (d : Fin k → ℕ),
    (∀ j, (p j : B) ∈ ℬ (d j)) ∧ (∑ j, d j = n) ∧
      (List.ofFn (fun j ↦ UniversalEnvelopingAlgebra.ι K (p j))).prod = u}

/-- Definitional unfolding of `Bialgebra.primSpanGrade`. -/
theorem primSpanGrade_def (ℬ : ℕ → Submodule K B) (n : ℕ) :
    primSpanGrade K ℬ n = Submodule.span K {u | ∃ (k : ℕ) (p : Fin k → primitiveLieSubalgebra K B)
      (d : Fin k → ℕ), (∀ j, (p j : B) ∈ ℬ (d j)) ∧ (∑ j, d j = n) ∧
        (List.ofFn (fun j ↦ UniversalEnvelopingAlgebra.ι K (p j))).prod = u} := (rfl)
end GradedBase
section GradedField
variable {K B : Type*} [Field K] [Ring B] [Bialgebra K B]
/-- In a connected $\mathbb{N}$-graded bialgebra, `eulerianIdempotent` preserves `ℬ n`. -/
theorem eulerianIdempotent_mem_grade (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] [IsTakeuchiConilpotent K B] {n : ℕ} {x : B} (hx : x ∈ ℬ n) :
    eulerianIdempotent K B x ∈ ℬ n := by
  rw [eulerianIdempotent_apply_of_forall_ge x (n + 1) fun _ hm ↦
    augEndConvPow_eq_zero_of_mem_grade (ℬ := ℬ) hm hx]
  exact sum_mem fun m _ ↦ Submodule.smul_mem _ _ (augEndConvPow_mem_grade ℬ m hx)

private lemma convPow_eulerian_eq_zero_of_lt (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] [IsTakeuchiConilpotent K B] : ∀ (m : ℕ) (x : B) {d : ℕ},
    x ∈ ℬ d → d < m → ((toConv (eulerianIdempotent K B)) ^ m) x = 0
  | 0, _, _, _, hlt => by omega
  | m + 1, x, d, hx, _ => by
    rw [pow_succ', LinearMap.convMul_apply]; change _ ∈ (⊥ : Submodule K B)
    refine map_comul_mem_of_isConnectedGraded ℬ hx (LinearMap.mul' K B ∘ₗ _root_.TensorProduct.map
      (toConv (eulerianIdempotent K B)).ofConv ((toConv (eulerianIdempotent K B)) ^ m).ofConv)
      ⊥ fun i j _ u hu v hv ↦ ?_
    simp only [LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, Submodule.mem_bot]
    rcases eq_or_ne i 0 with rfl | hi0
    · obtain ⟨r, hr⟩ := grade_zero_le_range (ℬ := ℬ) hu
      rw [← hr, Algebra.linearMap_apply, eulerianIdempotent_algebraMap, zero_mul]
    · rw [convPow_eulerian_eq_zero_of_lt ℬ m v hv (by omega), mul_zero]
end GradedField
section GradedCharZero
variable {K B : Type*} [Field K] [CharZero K] [Ring B] [Bialgebra K B]
/-- `eulerianIdempotent` maps `ℬ n` into `(primitiveLieSubalgebra K B).toSubmodule ⊓ ℬ n`. -/
theorem eulerianIdempotent_mem_primitive_inf_grade (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B]
    {n : ℕ} {x : B} (hx : x ∈ ℬ n) :
    eulerianIdempotent K B x ∈ (primitiveLieSubalgebra K B).toSubmodule ⊓ ℬ n :=
  ⟨mem_primitive_eulerianIdempotent x, eulerianIdempotent_mem_grade ℬ hx⟩

/-- Homogeneous components of any `x ∈ primitiveLieSubalgebra K B` are primitive. -/
theorem mem_primitiveLieSubalgebra_decompose (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] [Coalgebra.IsCocomm K B] {x : B} (hx : x ∈ primitiveLieSubalgebra K B)
    (n : ℕ) : (DirectSum.decompose ℬ x n : B) ∈ primitiveLieSubalgebra K B := by classical
  let _ : IsTakeuchiConilpotent K B := IsConnectedGraded.isTakeuchiConilpotent ℬ
  by_cases hn : n ∈ (DirectSum.decompose ℬ x).support
  · have hd : DirectSum.decompose ℬ x = ∑ k ∈ (DirectSum.decompose ℬ x).support,
        DirectSum.of (fun k ↦ ℬ k) k ⟨eulerianIdempotent K B (DirectSum.decompose ℬ x k : B),
          eulerianIdempotent_mem_grade ℬ (DirectSum.decompose ℬ x k).2⟩ := by
      conv_lhs => rw [← eulerianIdempotent_apply_of_isPrimitiveElem
        (mem_primitiveLieSubalgebra.mp hx), ← DirectSum.sum_support_decompose ℬ x, map_sum]
      rw [DirectSum.decompose_sum]
      exact Finset.sum_congr rfl fun k _ ↦ DirectSum.decompose_of_mem ℬ _
    have hc := congrArg (fun z : DirectSum ℕ (fun k ↦ ℬ k) ↦ (z n : B)) hd
    rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum] at hc
    simp_rw [DirectSum.coe_of_apply, apply_ite Subtype.val, ZeroMemClass.coe_zero] at hc
    rw [Finset.sum_eq_single n (fun k _ hkn ↦ ite_eq_right fun h ↦ (hkn h).elim)
      (fun hnot ↦ (hnot hn).elim), ite_eq_left rfl] at hc
    exact hc ▸ mem_primitive_eulerianIdempotent _
  · rw [DFinsupp.notMem_support_iff.1 hn, ZeroMemClass.coe_zero]; exact zero_mem _

variable (K) in
/-- **Cartier–Milnor–Moore equivalence for connected $\mathbb{N}$-graded bialgebras**. -/
noncomputable def cartierMilnorMooreEquivOfConnectedGraded (ℬ : ℕ → Submodule K B)
    [GradedAlgebra ℬ] [IsConnectedGraded K ℬ] [Coalgebra.IsCocomm K B] :
    UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B) ≃ₐc[K] B :=
  let _ : IsTakeuchiConilpotent K B := IsConnectedGraded.isTakeuchiConilpotent ℬ
  cartierMilnorMooreEquiv K B

/-- Forward evaluation of `Bialgebra.cartierMilnorMooreEquivOfConnectedGraded`. -/
@[simp, grind =] theorem cartierMilnorMooreEquivOfConnectedGraded_apply (ℬ : ℕ → Submodule K B)
    [GradedAlgebra ℬ] [IsConnectedGraded K ℬ] [Coalgebra.IsCocomm K B]
    (u : UniversalEnvelopingAlgebra K (primitiveLieSubalgebra K B)) :
    cartierMilnorMooreEquivOfConnectedGraded K ℬ u = primitiveLiftBialgHom K B u := (rfl)

variable (K) in
/-- Preimage grading `Bialgebra.preimageGrade K ℬ` equips $U(\mathrm{Prim}(B))$ as graded. -/
@[instance_reducible] noncomputable def gradedAlgebraPreimageGrade (ℬ : ℕ → Submodule K B)
    [GradedAlgebra ℬ] [IsConnectedGraded K ℬ] [Coalgebra.IsCocomm K B] :
    GradedAlgebra (preimageGrade K ℬ) := by classical
  let e := cartierMilnorMooreEquivOfConnectedGraded K ℬ
  let cInv (n : ℕ) : ↥(ℬ n) →+ ↥(preimageGrade K ℬ n) :=
    ⟨⟨fun b ↦ ⟨e.symm b.1, (mem_preimageGrade_iff ℬ n _).2 ((e.apply_symm_apply b.1).symm ▸ b.2)⟩,
      Subtype.ext (map_zero e.symm)⟩, fun _ _ ↦ Subtype.ext (map_add e.symm _ _)⟩
  let dmap := DirectSum.toAddMonoid fun n ↦ (DirectSum.of _ n).comp (cInv n)
  exact {
    one_mem := by simp [SetLike.GradedOne.one_mem]
    mul_mem := fun {i j x y} hx hy ↦ by
      rw [mem_preimageGrade_iff] at hx hy ⊢; rw [map_mul]; exact SetLike.GradedMul.mul_mem hx hy
    decompose' := fun u ↦ dmap (DirectSum.decompose ℬ (e u))
    left_inv := fun u ↦ by
      have hc (z : DirectSum ℕ (fun n ↦ ↥(ℬ n))) : DirectSum.coeAddMonoidHom
          (preimageGrade K ℬ) (dmap z) = e.symm (DirectSum.coeAddMonoidHom ℬ z) := by
        induction z using DirectSum.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | of _ _ => simp [dmap, cInv]
      exact (hc _).trans (by change e.symm ((DirectSum.decomposeAlgEquiv ℬ).symm
        (DirectSum.decomposeAlgEquiv ℬ (e u))) = u; simp)
    right_inv := fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ =>
        dsimp only; rw [map_add, map_add, DirectSum.decompose_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | of i u =>
        simp only [DirectSum.coeAddMonoidHom_of, DirectSum.decompose_of_mem ℬ (x := e u.1) u.2,
          dmap, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply]
        congr 1; exact Subtype.ext (e.symm_apply_apply u.1) }

/-- The preimage grading `Bialgebra.preimageGrade K ℬ` satisfies `Bialgebra.IsConnectedGraded`. -/
theorem isConnectedGraded_preimageGrade (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] [Coalgebra.IsCocomm K B] :
    let _ : GradedAlgebra (preimageGrade K ℬ) := gradedAlgebraPreimageGrade K ℬ
    IsConnectedGraded K (preimageGrade K ℬ) := by
  let _ : GradedAlgebra (preimageGrade K ℬ) := gradedAlgebraPreimageGrade K ℬ
  let e := cartierMilnorMooreEquivOfConnectedGraded K ℬ
  refine ⟨fun u hu ↦ ?_, fun n hn u hu ↦ ?_, fun n u hu ↦ ?_⟩
  · obtain ⟨r, hr⟩ := grade_zero_le_range (ℬ := ℬ) ((mem_preimageGrade_iff ℬ 0 u).1 hu)
    exact ⟨r, e.injective ((AlgHomClass.commutes e r).trans hr)⟩
  · rw [← CoalgHomClass.counit_comp_apply (primitiveLiftBialgHom K B)]
    exact counit_eq_zero_of_mem_pos (ℬ := ℬ) hn hu
  · have hcom := comul_mem_antidiagonal (ℬ := ℬ) ((mem_preimageGrade_iff ℬ n u).1 hu)
    rw [← CoalgHomClass.map_comp_comul_apply (primitiveLiftBialgHom K B)] at hcom
    let einv := _root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
    rw [← show einv (_root_.TensorProduct.map (primitiveLiftBialgHom K B).toLinearMap
        (primitiveLiftBialgHom K B).toLinearMap (Coalgebra.comul (R := K) u)) =
        Coalgebra.comul (R := K) u from by
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, show e.symm.toLinearMap ∘ₗ
        (primitiveLiftBialgHom K B).toLinearMap = LinearMap.id from LinearMap.ext
        e.symm_apply_apply, _root_.TensorProduct.map_id, LinearMap.id_apply],
      ← Submodule.mem_comap]
    refine (sum_submodule_le_iff'.mpr fun ij hij ↦ ?_) hcom; rintro _ ⟨t, rfl⟩
    rw [Submodule.mem_comap]; induction t using _root_.TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
    | tmul a b =>
      simp only [einv, map_tmul, Submodule.subtype_apply]
      exact IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
        LinearMap.range (_root_.TensorProduct.map (preimageGrade K ℬ kl.1).subtype
          (preimageGrade K ℬ kl.2).subtype)) (fun _ _ ↦ zero_le) hij)
        ⟨⟨e.symm a.1, (mem_preimageGrade_iff ℬ _ _).2 ((e.apply_symm_apply _).symm ▸ a.2)⟩ ⊗ₜ[K]
          ⟨e.symm b.1, (mem_preimageGrade_iff ℬ _ _).2 ((e.apply_symm_apply _).symm ▸ b.2)⟩, rfl⟩

private lemma convPow_eulerian_mem_map_primSpanGrade (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] [IsTakeuchiConilpotent K B] [Coalgebra.IsCocomm K B] :
    ∀ (m n : ℕ) {x : B}, x ∈ ℬ n → ((toConv (eulerianIdempotent K B)) ^ m) x ∈
      Submodule.map (primitiveLiftBialgHom K B).toLinearMap (primSpanGrade K ℬ n)
  | 0, 0, x, _ => by
    rw [pow_zero]; exact ⟨algebraMap K _ (Coalgebra.counit (R := K) x), by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, by simp, by simp⟩),
      AlgHomClass.commutes (primitiveLiftBialgHom K B) _⟩
  | 0, n + 1, x, hx => by
    rw [pow_zero]; change algebraMap K B (Coalgebra.counit (R := K) x) ∈ _
    simp [counit_eq_zero_of_mem_pos (ℬ := ℬ) (Nat.succ_pos n) hx]
  | m + 1, n, x, hx => by
    rw [pow_succ', LinearMap.convMul_apply]
    refine map_comul_mem_of_isConnectedGraded ℬ hx (LinearMap.mul' K B ∘ₗ _root_.TensorProduct.map
      (eulerianIdempotent K B) ((toConv (eulerianIdempotent K B)) ^ m).ofConv)
      (Submodule.map (primitiveLiftBialgHom K B).toLinearMap (primSpanGrade K ℬ n))
      fun i j hij u hu _ hv ↦ ?_
    simp only [LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply]
    obtain ⟨w, hw, hweq⟩ := convPow_eulerian_mem_map_primSpanGrade ℬ m j hv
    refine ⟨UniversalEnvelopingAlgebra.ι K ⟨eulerianIdempotent K B u,
      mem_primitive_eulerianIdempotent _⟩ * w, ?_, ?_⟩
    · clear hweq; induction hw using Submodule.span_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | smul r _ _ hs => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hs
      | mem _ hy =>
        rcases hy with ⟨k, p, d, hpd, hsum, rfl⟩
        refine Submodule.subset_span ⟨k + 1, Fin.cons ⟨eulerianIdempotent K B u,
          mem_primitive_eulerianIdempotent _⟩ p, Fin.cons i d, Fin.cases
          (eulerianIdempotent_mem_grade ℬ hu) hpd, by simp [Fin.sum_univ_succ, hsum, hij],
          by rw [List.ofFn_succ, List.prod_cons]; rfl⟩
    · change (primitiveLiftBialgHom K B) _ = _
      rw [map_mul, primitiveLiftBialgHom_ι]; exact congrArg (_ * ·) hweq

/-- `Bialgebra.preimageGrade K ℬ n` coincides with `Bialgebra.primSpanGrade K ℬ n`. -/
theorem preimageGrade_eq_primSpanGrade (ℬ : ℕ → Submodule K B) [GradedAlgebra ℬ]
    [IsConnectedGraded K ℬ] [Coalgebra.IsCocomm K B] (n : ℕ) :
    preimageGrade K ℬ n = primSpanGrade K ℬ n := by
  let _ : IsTakeuchiConilpotent K B := IsConnectedGraded.isTakeuchiConilpotent ℬ
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [mem_preimageGrade_iff] at hu; let b := primitiveLiftBialgHom K B u
    obtain ⟨N, hN, hbN⟩ := exists_ge_id_eq_sum_convPow_eulerian (K := K) (n + 1) b
    have h_id : b = ∑ m ∈ Finset.range (n + 1),
        ((m.factorial : K)⁻¹) • ((toConv (eulerianIdempotent K B)) ^ m) b :=
      hbN.trans (Finset.sum_subset (Finset.range_mono ((le_max_right 2 (n + 1)).trans hN))
        fun m _ hm ↦ by rw [convPow_eulerian_eq_zero_of_lt ℬ m b hu (by
          rw [Finset.mem_range, not_lt] at hm; omega), smul_zero]).symm
    obtain ⟨u', _, hu'eq⟩ := (h_id ▸ sum_mem fun m _ ↦ Submodule.smul_mem _ _
      (convPow_eulerian_mem_map_primSpanGrade ℬ m n hu) :
      b ∈ Submodule.map (primitiveLiftBialgHom K B).toLinearMap (primSpanGrade K ℬ n))
    rwa [← injective_primitiveLiftBialgHom hu'eq]
  · rintro u ⟨k, p, d, hpd, hsum, rfl⟩; change primitiveLiftBialgHom K B _ ∈ ℬ n
    rw [← hsum, map_list_prod]; clear hsum; induction k with
    | zero => simpa using SetLike.GradedOne.one_mem
    | succ k ih =>
      rw [List.ofFn_succ, List.map_cons, List.prod_cons, Fin.sum_univ_succ]
      exact SetLike.GradedMul.mul_mem (by simpa [primitiveLiftBialgHom_ι] using hpd 0)
        (ih (fun j ↦ p j.succ) (fun j ↦ d j.succ) (fun j ↦ hpd j.succ))
end GradedCharZero

end ConnectedGradedCharacterization

/-! ### 6. Positive and Sharpness Witnesses -/

section Witnesses
attribute [local instance 100] LieRing.ofAssociativeRing

section PolyRat
open AddMonoidAlgebra (coeff)
open Polynomial (X C lcoeff comul_X comul_X_pow counit_X coeff_X_pow coeff_C_mul_X
  coeff_monomial_apply lcoeff_apply coeff_X_of_ne_one coeff_one counit_monomial smul_X_eq_monomial
  C_mul' monomialSubmodule X_pow_mem_monomialSubmodule)
private lemma mul_lcoeff_comul_polynomial_rat (i j : ℕ) (p : Polynomial ℚ) :
    LinearMap.mul' ℚ ℚ (_root_.TensorProduct.map (lcoeff ℚ i) (lcoeff ℚ j)
      (Coalgebra.comul (R := ℚ) p)) = ((i + j).choose i : ℚ) * p.coeff (i + j) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp only [map_add, Polynomial.coeff_add, h₁, h₂, mul_add]
  | monomial k _ =>
    rw [← smul_X_eq_monomial, map_smul, map_smul, map_smul, comul_X_pow, map_sum, map_sum,
      smul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul]
    have ht (ab : ℕ × ℕ) (h : ab ≠ (i, j)) : LinearMap.mul' ℚ ℚ (_root_.TensorProduct.map
        (lcoeff ℚ i) (lcoeff ℚ j) (k.choose ab.1 • ((X ^ ab.1) ⊗ₜ[ℚ] (X ^ ab.2)))) = 0 := by
      rw [map_nsmul, map_nsmul, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, lcoeff_apply,
        lcoeff_apply, coeff_X_pow, coeff_X_pow, nsmul_eq_mul]
      rcases (show ab.1 ≠ i ∨ ab.2 ≠ j by contrapose! h; exact Prod.ext h.1 h.2) with h | h <;>
        simp [h.symm]
    by_cases hk : k = i + j
    · subst hk; rw [Finset.sum_eq_single (i, j) (fun _ _ h ↦ ht _ h)
        (fun h ↦ (h (by simp)).elim), map_nsmul, map_nsmul, _root_.TensorProduct.map_tmul,
        LinearMap.mul'_apply]; simp [mul_comm]
    · rw [Finset.sum_eq_zero fun ab hab ↦ ht ab fun h ↦ hk (by
        simpa [h] using (Finset.mem_antidiagonal.1 hab).symm)]; simp [Ne.symm hk]

/-- In `Polynomial ℚ`, an element is primitive iff it is a scalar multiple of `Polynomial.X`. -/
theorem isPrimitiveElem_polynomial_rat_iff (p : Polynomial ℚ) :
    IsPrimitiveElem ℚ p ↔ ∃ c : ℚ, p = Polynomial.C c * Polynomial.X := by
  refine ⟨fun hp ↦ ⟨p.coeff 1, AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [coeff_C_mul_X]; rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := Nat.lt_one_iff.1 hn0
      have hc0 (q : Polynomial ℚ) : q.coeff 0 = Coalgebra.counit (R := ℚ) q := by
        induction q using Polynomial.induction_on' with
        | add _ _ h₁ h₂ => simp only [Polynomial.coeff_add, map_add, h₁, h₂]
        | monomial _ _ => rw [coeff_monomial_apply, counit_monomial]
      rw [hc0 p, hp.counit_eq_zero]; simp
    · simp
    · let φ := LinearMap.mul' ℚ ℚ ∘ₗ _root_.TensorProduct.map (lcoeff ℚ 1) (lcoeff ℚ (n - 1))
      have hev := congrArg φ hp.comul_eq_tmul_add_tmul
      rw [show φ (Coalgebra.comul (R := ℚ) p) = (n : ℚ) * p.coeff n from by
          simpa [φ, show 1 + (n - 1) = n by omega] using
            mul_lcoeff_comul_polynomial_rat 1 (n - 1) p,
        show φ (1 ⊗ₜ[ℚ] p + p ⊗ₜ[ℚ] 1) = 0 from by
          simp [φ, show n - 1 ≠ 0 by omega, coeff_one]] at hev
      rw [ite_eq_right (by omega),
        (mul_eq_zero.1 hev).resolve_left (Nat.cast_ne_zero.2 (by omega))]
  · rw [hc, C_mul']; exact IsSkewPrimitiveElem.smul ⟨counit_X, by rw [comul_X, add_comm]⟩ c

/-- Positive witness on `Polynomial ℚ` (`ℚ[X]`): CMM holds and `eulerianIdempotent` fixes `X`
and annihilates `X ^ 2`. -/
theorem polynomial_rat_cartierMilnorMoore_witness :
    Nontrivial (Polynomial ℚ) ∧ IsTakeuchiConilpotent ℚ (Polynomial ℚ) ∧
      Coalgebra.IsCocomm ℚ (Polynomial ℚ) ∧
      Function.Bijective (primitiveLiftBialgHom ℚ (Polynomial ℚ)) ∧
      eulerianIdempotent ℚ (Polynomial ℚ) Polynomial.X = Polynomial.X ∧
      eulerianIdempotent ℚ (Polynomial ℚ) (Polynomial.X ^ 2) = 0 ∧
      (cartierMilnorMooreEquiv ℚ (Polynomial ℚ)).symm Polynomial.X =
        UniversalEnvelopingAlgebra.ι ℚ ⟨Polynomial.X, mem_primitiveLieSubalgebra.mpr
          ⟨Polynomial.counit_X, by rw [Polynomial.comul_X, add_comm]⟩⟩ := by
  have hX : IsPrimitiveElem ℚ (X : Polynomial ℚ) := ⟨counit_X, by rw [comul_X, add_comm]⟩
  have hX2 : eulerianIdempotent ℚ (Polynomial ℚ) (X ^ 2) = 0 := by
    have he := eulerianIdempotent_mem_primitive_inf_grade (ℬ := monomialSubmodule ℚ)
      (X_pow_mem_monomialSubmodule ℚ 2)
    obtain ⟨c, hc⟩ := (isPrimitiveElem_polynomial_rat_iff _).1
      (mem_primitiveLieSubalgebra.mp he.1); obtain ⟨_, hr⟩ := he.2
    have h1 := congrArg (·.coeff 1) (hc.symm.trans hr.symm)
    simp only [coeff_monomial_apply, coeff_C_mul_X] at h1; norm_num at h1
    rw [hc, h1, map_zero, zero_mul]
  exact ⟨inferInstance, inferInstance, inferInstance, bijective_primitiveLiftBialgHom,
    eulerianIdempotent_apply_of_isPrimitiveElem hX, hX2,
    cartierMilnorMooreEquiv_symm_apply_primitive ⟨_, mem_primitiveLieSubalgebra.mpr hX⟩⟩

/-- Negative witness: `Polynomial (ZMod 2)` fails injectivity of `primitiveLiftBialgHom` and
bivariate `MvPolynomial.aeval`. -/
theorem polynomial_zmodTwo_not_injective_primitiveLiftBialgHom :
    let B := Polynomial (ZMod 2)
    Nontrivial B ∧ Coalgebra.IsCocomm (ZMod 2) B ∧ IsTakeuchiConilpotent (ZMod 2) B ∧
      IsPrimitiveElem (ZMod 2) (Polynomial.X : B) ∧
      IsPrimitiveElem (ZMod 2) ((Polynomial.X : B) ^ 2) ∧
      ¬ Function.Injective (primitiveLiftBialgHom (ZMod 2) B) ∧
      ¬ Function.Injective (MvPolynomial.aeval (R := ZMod 2)
        ![(Polynomial.X : B), (Polynomial.X : B) ^ 2]) := by
  let B := Polynomial (ZMod 2)
  have hX : IsPrimitiveElem (ZMod 2) (X : B) := ⟨counit_X, by rw [comul_X, add_comm]⟩
  have hX2 : IsPrimitiveElem (ZMod 2) ((X : B) ^ 2) := ⟨by simp [counit_X], by
    rw [comul_X_pow 2, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; rw [show (2 : ℕ).choose 1 • (((X : B) ^ 1) ⊗ₜ[ZMod 2] ((X : B) ^ 1)) = 0 by
      rw [pow_one, ← Nat.cast_smul_eq_nsmul (ZMod 2),
        (by decide : ((2 : ℕ).choose 1 : ZMod 2) = 0), zero_smul]]; simp⟩
  have hlift : ¬ Function.Injective (primitiveLiftBialgHom (ZMod 2) B) := fun hinj ↦ by
    let φ : primitiveLieSubalgebra (ZMod 2) B →ₗ⁅ZMod 2⁆ ZMod 2 :=
      ⟨(lcoeff (ZMod 2) 2).comp (primitiveLieSubalgebra (ZMod 2) B).toSubmodule.subtype,
        fun {a b} ↦ by
          rw [show ⁅a, b⁆ = 0 from Subtype.ext (sub_eq_zero.2 (mul_comm _ _))]
          simp [LieRing.of_associative_ring_bracket, mul_comm]⟩
    have hF := congrArg (UniversalEnvelopingAlgebra.lift (ZMod 2) φ) (@hinj
      (UniversalEnvelopingAlgebra.ι (ZMod 2) ⟨X, mem_primitiveLieSubalgebra.mpr hX⟩ ^ 2)
      (UniversalEnvelopingAlgebra.ι (ZMod 2) ⟨X ^ 2, mem_primitiveLieSubalgebra.mpr hX2⟩)
      (by simp only [map_pow]; rw [primitiveLiftBialgHom_ι, primitiveLiftBialgHom_ι]))
    simp only [map_pow, UniversalEnvelopingAlgebra.lift_ι_apply] at hF
    change (coeff (X : B) 2) ^ 2 = coeff ((X : B) ^ 2) 2 at hF
    simp [coeff_X_of_ne_one, coeff_X_pow] at hF
  have haev : ¬ Function.Injective (MvPolynomial.aeval (R := ZMod 2)
      ![(X : B), (X : B) ^ 2]) := fun hinj ↦ by
    have hc := congrArg (·.coeff (Finsupp.single 1 1)) (hinj (by simp) :
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 - MvPolynomial.X 1 = 0)
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X,
      show Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 from fun h ↦ by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h] at hc
  exact ⟨inferInstance, inferInstance, inferInstance, hX, hX2, hlift, haev⟩
end PolyRat
open MonoidAlgebra (single coeff_single coeff_smul_apply one_def single_mul_single
  isGroupLikeElem_single_one) in
/-- Negative witness: `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` fails `IsTakeuchiConilpotent`
and surjectivity of `Bialgebra.primitiveLiftBialgHom`. -/
theorem monoidAlgebra_zmodTwo_not_surjective_primitiveLiftBialgHom :
    let B := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
    Nontrivial B ∧ Coalgebra.IsCocomm ℚ B ∧ primitiveLieSubalgebra ℚ B = ⊥ ∧
      ¬ IsTakeuchiConilpotent ℚ B ∧ ¬ Function.Surjective (primitiveLiftBialgHom ℚ B) := by
  let B := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1; let g : B := single g₁ 1
  have hg₁ : (1 : Multiplicative (ZMod 2)) ≠ g₁ :=
    fun h ↦ by simpa [g₁] using congrArg Multiplicative.toAdd h
  have hcs (a b : Multiplicative (ZMod 2)) : (single a 1 : B).coeff b = if a = b then 1 else 0 :=
    by rw [coeff_single, Finsupp.single_apply]
  have hdecomp (x : B) : x = x.coeff 1 • 1 + x.coeff g₁ • g := by
    ext m; rw [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_smul_apply,
      coeff_smul_apply, one_def, hcs, hcs]
    rcases (show m = 1 ∨ m = g₁ by
      generalize hk : Multiplicative.toAdd m = k; fin_cases k <;> [left; right] <;>
        exact Multiplicative.toAdd.injective hk) with rfl | rfl <;> simp [hg₁, hg₁.symm]
  have hgl : IsGroupLikeElem ℚ g := isGroupLikeElem_single_one g₁
  let φ₁ : B →ₗ[ℚ] ℚ := ⟨⟨(·.coeff g₁), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hφ1 : φ₁ 1 = 0 := (hcs 1 g₁).trans (ite_eq_right hg₁)
  have hφg : φ₁ g = 1 := (hcs g₁ g₁).trans (ite_eq_left rfl)
  have hprim : primitiveLieSubalgebra ℚ B = ⊥ := eq_bot_iff.2 fun x hx ↦ by
    change IsPrimitiveElem ℚ x at hx
    have hev := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ _root_.TensorProduct.map φ₁ φ₁)
      hx.comul_eq_tmul_add_tmul
    conv_lhs at hev => rw [hdecomp x, map_add, map_smul, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, hgl.comul_eq_tmul_self]
    simp only [LinearMap.comp_apply, map_add, map_smul, _root_.TensorProduct.map_tmul,
      LinearMap.mul'_apply, hφ1, hφg, mul_zero, zero_mul, mul_one, smul_eq_mul, add_zero,
      zero_add] at hev
    have hc := hx.counit_eq_zero
    conv_lhs at hc => rw [hdecomp x]; simp [Bialgebra.counit_one, hgl.counit_eq_one]
    rw [LieSubalgebra.mem_bot, hdecomp x, show x.coeff 1 = 0 by linarith, hev, zero_smul,
      zero_smul, add_zero]
  have hnot_nil : ¬ IsTakeuchiConilpotent ℚ B := fun hnil ↦ by
    have haug : augEnd ℚ B g = g - 1 := by
      rw [augEnd_apply, hgl.counit_eq_one, Algebra.algebraMap_eq_smul_one, one_smul]
    have hesq : (g - 1) * (g - 1) = (-2 : ℚ) • (g - 1) := by
      have hgsq : g * g = 1 := by
        dsimp only [g]; rw [single_mul_single, show g₁ * g₁ = 1 from
          Multiplicative.toAdd.injective (by decide : (1 : ZMod 2) + 1 = 0), mul_one, ← one_def]
      rw [Algebra.smul_def, sub_mul, mul_sub, mul_sub, hgsq]
      simp only [one_mul, mul_one, map_neg, map_ofNat]; ring
    have hpow (m : ℕ) : augEndConvPow ℚ B (m + 1) g = (-2 : ℚ) ^ m • (g - 1) := by
      induction m with
      | zero => simp [haug]
      | succ m ih =>
        rw [augEndConvPow_succ, LinearMap.convMul_apply, hgl.comul_eq_tmul_self,
          _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, haug, ih, mul_smul_comm, hesq,
          smul_smul, mul_comm ((-2 : ℚ) ^ m), ← pow_succ']
    obtain ⟨N, hN⟩ := @IsTakeuchiConilpotent.exists_augEndConvPow_eq_zero ℚ B _ _ _ hnil g
    exact pow_ne_zero N (by norm_num : (-2 : ℚ) ≠ 0) (by
      simpa [hpow N, hφg, hφ1] using congrArg φ₁ (hN (N + 1) (Nat.le_succ N)))
  have hnot_surj : ¬ Function.Surjective (primitiveLiftBialgHom ℚ B) := fun hsurj ↦ by
    have hu_bot (u : UniversalEnvelopingAlgebra ℚ (primitiveLieSubalgebra ℚ B)) :
        primitiveLiftBialgHom ℚ B u ∈ (⊥ : Subalgebra ℚ B) := by
      induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
      | ι x =>
        rw [primitiveLiftBialgHom_ι,
          (LieSubalgebra.mem_bot (R := ℚ) (L := B) (x : B)).1 (hprim ▸ x.2)]; exact zero_mem _
      | algebraMap r => rw [AlgHomClass.commutes]; exact Subalgebra.algebraMap_mem _ r
      | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    obtain ⟨u, hu⟩ := hsurj g; obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (hu ▸ hu_bot u)
    exact zero_ne_one (α := ℚ)
      (by simpa [Algebra.algebraMap_eq_smul_one, hφ1, hφg] using congrArg φ₁ hr)
  exact ⟨⟨⟨g, 0, fun h ↦ one_ne_zero (hφg ▸ map_zero φ₁ ▸ congrArg φ₁ h)⟩⟩,
    inferInstance, hprim, hnot_nil, hnot_surj⟩
end Witnesses
end Bialgebra
