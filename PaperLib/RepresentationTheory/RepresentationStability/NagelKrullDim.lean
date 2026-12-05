module

public import PaperLib.RepresentationTheory.RepresentationStability.FIAlgebra
public import Mathlib.RingTheory.KrullDimension.Basic

import PaperLib.RepresentationTheory.RepresentationStability.HigmanWord
import PaperLib.RingTheory.Groebner.InitialIdealDim
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Nagel's Krull Dimension Linearity Theorem for $\mathrm{FI}$-Modules

This module develops the degreewise module Krull dimension API for $\mathrm{FI}$-modules over an
$\mathrm{FI}$-algebra and proves **Nagel's Krull dimension linearity theorem** for finitely
generated $\mathrm{FI}$-modules over the polynomial tensor power $\mathrm{FI}$-algebra
$(B^{\otimes d})_\bullet = K[\mathrm{Fin}\,d \times \mathrm{Fin}\,\bullet]$ over an arbitrary
field $K$.

## Main declarations

* `ringKrullDim_quotient_biInf`, `ringKrullDim_quotient_iInf`: general commutative-algebra formula
  $\dim(R / \bigcap_{i \in s} J_i) = \sup_{i \in s} \dim(R / J_i)$ for finite intersections of
  ideals.
* `FIAlgebra.Mod.Iso`, `FIAlgebra.Mod.TailIsoFrom`, `FIAlgebra.Mod.krullDim`,
  `FIAlgebra.Mod.krullDim_def`, `FIAlgebra.Mod.krullDim_eq_bot_iff`,
  `FIAlgebra.Mod.krullDim_ne_bot_iff`, `FIAlgebra.Mod.krullDim_shift`,
  `FIAlgebra.Mod.Iso.krullDim_eq`, `FIAlgebra.Mod.TailIsoFrom.krullDim_eq`,
  `FIAlgebra.Mod.krullDim_ofQuotient`, `FIAlgebra.Mod.krullDim_ofSelf`,
  `FIAlgebra.Mod.krullDim_ofHom`: module Krull dimension API and invariance under isomorphisms and
  tail isomorphisms.
* `FIAlgebra.Mod.eventually_subsingleton_or_linear_krullDim_piTensorPower`: Nagel's dichotomy for
  any finitely generated $\mathrm{FI}$-module $M$ over `FIAlgebra.piTensorPower K d` ($K$ a field):
  either $M_n$ is eventually trivial ($\dim M_n = \bot$) or there exist $A \in \mathbb{N}$,
  $B \in \mathbb{Z}$, $N \in \mathbb{N}$ such that $\dim M_n = A n + B \in \mathbb{N}$ for all
  $n \ge N$.
* `FIAlgebra.Mod.eventually_linear_krullDim_piTensorPower_of_frequently_nontrivial`,
  `FIAlgebra.Mod.eventually_linear_krullDim_piTensorPower_iff`: sharp characterization of eventual
  finite linear Krull dimension via non-eventual vanishing ($\forall N,\ \exists n \ge N,\ M_n
  \ne 0$).
* `FIAlgebra.Mod.krullDim_ofSelf_piTensorPower`,
  `FIAlgebra.Mod.krullDim_degZeroTorsionMod_of_pos`,
  `FIAlgebra.Mod.not_eventually_linear_krullDim_degZeroTorsionMod`,
  `FIAlgebra.Mod.evenParityMod`, `FIAlgebra.Mod.not_isFinitelyGenerated_evenParityMod`,
  `FIAlgebra.Mod.not_eventually_subsingleton_or_linear_krullDim_evenParityMod`: concrete positive
  and sharpness witnesses.
-/

@[expose] public section

universe u v w w₁ w₂

/-! ### 1. Finite Intersections and Quotient Krull Dimension -/

section CommRingKrullDim

private lemma exists_mem_le_of_biInf_le_prime {ι R : Type*} [CommRing R] (s : Finset ι)
    (J : ι → Ideal R) {P : Ideal R} (hP : P.IsPrime) (h : (⨅ i ∈ s, J i) ≤ P) :
    ∃ i ∈ s, J i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    have htop : (⊤ : Ideal R) ≤ P := by simpa using h
    exact hP.ne_top (top_unique htop)
  | @insert a t hat ih =>
    rw [Finset.iInf_insert] at h
    rcases hP.inf_le.mp h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hit, hiP⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hit, hiP⟩

/-- The Krull dimension of a quotient by a finite intersection of ideals equals the supremum of
the Krull dimensions of the individual quotients (including `⊥` when `s = ∅`). -/
theorem ringKrullDim_quotient_biInf {ι R : Type*} [CommRing R] (s : Finset ι) (J : ι → Ideal R) :
    ringKrullDim (R ⧸ ⨅ i ∈ s, J i) = ⨆ i ∈ s, ringKrullDim (R ⧸ J i) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective (biInf_le J hi)))
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  have hP : (l 0).1.asIdeal.IsPrime := (l 0).1.isPrime
  have hle : (⨅ i ∈ s, J i) ≤ (l 0).1.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).1 (l 0).2
  obtain ⟨i, his, hiP⟩ := exists_mem_le_of_biInf_le_prime s J hP hle
  let l' : LTSeries (PrimeSpectrum.zeroLocus ((J i : Ideal R) : Set R)) :=
    .mk l.length (fun k ↦ ⟨(l k).1, (PrimeSpectrum.mem_zeroLocus _ _).2 <|
        hiP.trans (l.monotone (Fin.zero_le k))⟩)
      fun _ _ hab ↦ Subtype.mk_lt_mk.mpr (l.strictMono hab)
  have hlen : (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J i) := by
    rw [ringKrullDim_quotient]; exact Order.LTSeries.length_le_krullDim l'
  exact le_iSup₂_of_le i his hlen

/-- The Krull dimension of a quotient by a `Finite`-indexed intersection of ideals equals the
supremum of the quotient Krull dimensions. -/
theorem ringKrullDim_quotient_iInf {ι R : Type*} [CommRing R] [Finite ι] (J : ι → Ideal R) :
    ringKrullDim (R ⧸ ⨅ i, J i) = ⨆ i, ringKrullDim (R ⧸ J i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hinf : (⨅ i, J i) = ⨅ i ∈ (Finset.univ : Finset ι), J i := by simp
  rw [hinf, ringKrullDim_quotient_biInf]; simp

end CommRingKrullDim

/-! ### 2. Module Isomorphisms, Tail Isomorphisms, and Krull Dimension API -/

namespace FIAlgebra
namespace Mod

section ModuleKrullDim

variable {R : Type u} [CommRing R] {A : FIAlgebra.{u, v} R}

/-- An isomorphism of $\mathrm{FI}$-modules over $A$. -/
@[ext] structure Iso (M : Mod.{u, v, w₁} A) (N : Mod.{u, v, w₂} A) :
    Type (max u v w₁ w₂) where
  /-- Degree-$n$ $A_n$-linear equivalence $M_n \simeq_{A_n} N_n$. -/
  objEquiv : ∀ n, M.obj n ≃ₗ[A.obj n] N.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : M.obj m),
    objEquiv n (M.map f x) = N.map f (objEquiv m x)

/-- A tail isomorphism of $\mathrm{FI}$-modules over $A$ starting at degree $N$. -/
@[ext] structure TailIsoFrom (N : ℕ) (M : Mod.{u, v, w₁} A) (M' : Mod.{u, v, w₂} A) :
    Type (max u v w₁ w₂) where
  /-- Degree-$n$ $A_n$-linear equivalence $M_n \simeq_{A_n} M'_n$ for $n \ge N$. -/
  objEquiv : ∀ {n : ℕ}, N ≤ n → (M.obj n ≃ₗ[A.obj n] M'.obj n)
  /-- Naturality on degrees $\ge N$. -/
  naturality : ∀ {m n : ℕ} (hm : N ≤ m) (f : Fin m ↪ Fin n) (x : M.obj m),
    objEquiv (hm.trans (Fin.le_of_embedding f)) (M.map f x) = M'.map f (objEquiv hm x)

private lemma annihilator_eq_of_linearEquiv {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}
    {n : ℕ} (e : M.obj n ≃ₗ[A.obj n] N.obj n) :
    M.annihilator n = N.annihilator n := by
  ext a; rw [mem_annihilator_iff, mem_annihilator_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ e.injective ?_⟩
  · rw [← e.apply_symm_apply y, ← LinearEquiv.map_smul, h (e.symm y), map_zero]
  · rw [LinearEquiv.map_smul, map_zero, h (e x)]

namespace Iso
variable {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}
/-- Identity isomorphism of an $\mathrm{FI}$-module. -/
def refl (M : Mod.{u, v, w} A) : Iso M M :=
  ⟨fun n ↦ LinearEquiv.refl (A.obj n) (M.obj n), fun _ _ ↦ rfl⟩

/-- Inverse isomorphism of $\mathrm{FI}$-modules. -/
def symm (e : Iso M N) : Iso N M :=
  ⟨fun n ↦ (e.objEquiv n).symm, fun f y ↦ (e.objEquiv _).injective (by simp [e.naturality])⟩

/-- Composition of $\mathrm{FI}$-module isomorphisms. -/
def trans {P : Mod A} (e₁ : Iso M N) (e₂ : Iso N P) : Iso M P :=
  ⟨fun n ↦ (e₁.objEquiv n).trans (e₂.objEquiv n), fun f x ↦
    (congrArg (e₂.objEquiv _) (e₁.naturality f x)).trans (e₂.naturality f (e₁.objEquiv _ x))⟩

@[simp, grind =] lemma refl_objEquiv (n : ℕ) :
    (refl M).objEquiv n = LinearEquiv.refl (A.obj n) (M.obj n) := rfl

@[simp, grind =] lemma symm_objEquiv (e : Iso M N) (n : ℕ) :
    e.symm.objEquiv n = (e.objEquiv n).symm := rfl

@[simp, grind =] lemma trans_objEquiv {P : Mod A} (e₁ : Iso M N) (e₂ : Iso N P) (n : ℕ) :
    (e₁.trans e₂).objEquiv n = (e₁.objEquiv n).trans (e₂.objEquiv n) := rfl

lemma annihilator_eq (e : Iso M N) (n : ℕ) : M.annihilator n = N.annihilator n :=
  annihilator_eq_of_linearEquiv (e.objEquiv n)
end Iso

namespace TailIsoFrom
variable {N : ℕ} {M : Mod.{u, v, w₁} A} {M' : Mod.{u, v, w₂} A}
/-- Identity tail isomorphism from degree $N$. -/
def refl (N : ℕ) (M : Mod.{u, v, w} A) : TailIsoFrom N M M :=
  ⟨fun _ ↦ LinearEquiv.refl _ _, fun _ _ _ ↦ rfl⟩

/-- Inverse tail isomorphism of $\mathrm{FI}$-modules. -/
def symm (e : TailIsoFrom N M M') : TailIsoFrom N M' M :=
  ⟨fun hn ↦ (e.objEquiv hn).symm, fun hm f y ↦
    (e.objEquiv (hm.trans (Fin.le_of_embedding f))).injective (by simp [e.naturality hm f])⟩

/-- Composition of tail isomorphisms from the same threshold $N$. -/
def trans {P : Mod A} (e₁ : TailIsoFrom N M M') (e₂ : TailIsoFrom N M' P) :
    TailIsoFrom N M P :=
  ⟨fun hn ↦ (e₁.objEquiv hn).trans (e₂.objEquiv hn), fun hm f x ↦
    (congrArg (e₂.objEquiv _) (e₁.naturality hm f x)).trans
      (e₂.naturality hm f (e₁.objEquiv hm x))⟩

/-- Restrict a tail isomorphism from threshold $N$ to a larger threshold $N' \ge N$. -/
def mono {N' : ℕ} (e : TailIsoFrom N M M') (h : N ≤ N') : TailIsoFrom N' M M' :=
  ⟨fun hn ↦ e.objEquiv (h.trans hn), fun hm f x ↦ e.naturality (h.trans hm) f x⟩

/-- Promote a global isomorphism to a tail isomorphism from any degree $N$. -/
def ofIso (N : ℕ) (e : Iso M M') : TailIsoFrom N M M' :=
  ⟨fun {n} _ ↦ e.objEquiv n, fun _ f x ↦ e.naturality f x⟩

@[simp, grind =] lemma refl_objEquiv {n : ℕ} (hn : N ≤ n) :
    (refl N M).objEquiv hn = LinearEquiv.refl (A.obj n) (M.obj n) := rfl

@[simp, grind =] lemma symm_objEquiv (e : TailIsoFrom N M M') {n : ℕ} (hn : N ≤ n) :
    e.symm.objEquiv hn = (e.objEquiv hn).symm := rfl

@[simp, grind =] lemma trans_objEquiv {P : Mod A} (e₁ : TailIsoFrom N M M')
    (e₂ : TailIsoFrom N M' P) {n : ℕ} (hn : N ≤ n) :
    (e₁.trans e₂).objEquiv hn = (e₁.objEquiv hn).trans (e₂.objEquiv hn) := rfl

@[simp, grind =] lemma mono_objEquiv {N' : ℕ} (e : TailIsoFrom N M M') (h : N ≤ N') {n : ℕ}
    (hn : N' ≤ n) : (e.mono h).objEquiv hn = e.objEquiv (h.trans hn) := rfl

@[simp, grind =] lemma ofIso_objEquiv (N : ℕ) (e : Iso M M') {n : ℕ} (hn : N ≤ n) :
    (ofIso N e).objEquiv hn = e.objEquiv n := rfl

lemma annihilator_eq (e : TailIsoFrom N M M') {n : ℕ} (hn : N ≤ n) :
    M.annihilator n = M'.annihilator n := annihilator_eq_of_linearEquiv (e.objEquiv hn)
end TailIsoFrom

/-- Degree-$n$ Krull dimension of an $\mathrm{FI}$-module $M$ over $A$, defined as
$\dim(A_n / \mathrm{Ann}_{A_n}(M_n))$. -/
noncomputable def krullDim (M : Mod.{u, v, w} A) (n : ℕ) : WithBot ℕ∞ :=
  ringKrullDim (A.obj n ⧸ M.annihilator n)

lemma krullDim_def (M : Mod.{u, v, w} A) (n : ℕ) :
    M.krullDim n = ringKrullDim (A.obj n ⧸ M.annihilator n) := rfl

@[simp, grind =] lemma krullDim_eq_bot_iff (M : Mod.{u, v, w} A) (n : ℕ) :
    M.krullDim n = ⊥ ↔ Subsingleton (M.obj n) := by
  rw [krullDim_def, ringKrullDim_eq_bot_iff_subsingleton, Submodule.Quotient.subsingleton_iff,
    M.annihilator_eq_top_iff]

lemma krullDim_ne_bot_iff (M : Mod.{u, v, w} A) (n : ℕ) :
    M.krullDim n ≠ ⊥ ↔ Nontrivial (M.obj n) := by
  rw [ne_eq, krullDim_eq_bot_iff, not_subsingleton_iff_nontrivial]

lemma krullDim_shift (M : Mod.{u, v, w} A) (k n : ℕ) :
    (M.shift k).krullDim n = M.krullDim (n + k) := rfl

lemma Iso.krullDim_eq {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A} (e : Iso M N) (n : ℕ) :
    M.krullDim n = N.krullDim n := by rw [krullDim_def, krullDim_def, e.annihilator_eq n]

lemma TailIsoFrom.krullDim_eq {N : ℕ} {M : Mod.{u, v, w₁} A} {M' : Mod.{u, v, w₂} A}
    (e : TailIsoFrom N M M') {n : ℕ} (hn : N ≤ n) : M.krullDim n = M'.krullDim n := by
  rw [krullDim_def, krullDim_def, e.annihilator_eq hn]

lemma krullDim_ofQuotient (A : FIAlgebra.{u, v} R) (I : FIIdeal A) (n : ℕ) :
    (ofQuotient A I).krullDim n = ringKrullDim (A.obj n ⧸ I.carrier n) := by
  rw [krullDim_def, annihilator_ofQuotient]

lemma krullDim_ofSelf (A : FIAlgebra.{u, v} R) (n : ℕ) :
    (ofSelf A).krullDim n = ringKrullDim (A.obj n) := by
  rw [krullDim_def, annihilator_ofSelf]
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (A.obj n))

lemma krullDim_ofHom {B : FIAlgebra.{u, w} R} (φ : FIAlgebra.Hom A B) (n : ℕ) :
    (ofHom φ).krullDim n = ringKrullDim (A.obj n ⧸ φ.ker.carrier n) := by
  rw [krullDim_def, annihilator_ofHom]

end ModuleKrullDim

/-! ### 3. Reduction of Module Krull Dimension to Shifted Element Annihilators -/

section Reduction

variable {R : Type u} [CommRing R] {A : FIAlgebra.{u, v} R}

private lemma elemAnnihilator_perm_map (M : Mod.{u, v, w} A) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (y : M.obj n) :
    Ideal.map (A.permEquiv σ).toRingEquiv.toRingHom (M.elemAnnihilator y) =
      M.elemAnnihilator (M.map σ.toEmbedding y) := by
  refine le_antisymm ?_ fun a ha ↦ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change A.map σ.toEmbedding a ∈ M.elemAnnihilator (M.map σ.toEmbedding y)
    exact M.elemAnnihilator_map_mem σ.toEmbedding ha
  · have hmem : A.map σ⁻¹.toEmbedding a ∈ M.elemAnnihilator y := by
      have h1 := M.elemAnnihilator_map_mem σ⁻¹.toEmbedding ha
      rw [← M.map_comp_apply, show σ.toEmbedding.trans σ⁻¹.toEmbedding =
        Function.Embedding.refl (Fin n) by ext i; simp, M.map_id_apply] at h1
      exact h1
    have heq : (A.permEquiv σ).toRingEquiv (A.map σ⁻¹.toEmbedding a) = a := by
      change A.map σ.toEmbedding (A.map σ⁻¹.toEmbedding a) = a
      rw [← A.map_comp_apply, show σ⁻¹.toEmbedding.trans σ.toEmbedding =
        Function.Embedding.refl (Fin n) by ext i; simp, A.map_id_apply]
    exact heq ▸ Ideal.mem_map_of_mem _ hmem

private lemma ringKrullDim_elemAnnihilator_map_eq (M : Mod.{u, v, w} A) {m n k : ℕ}
    (h : k + m = n) (f : Fin m ↪ Fin n) (x : M.obj m) :
    ringKrullDim (A.obj n ⧸ M.elemAnnihilator (M.map f x)) =
      ringKrullDim (((A.shift m).obj k) ⧸ (M.elemAnnihilatorShiftFIIdeal x).carrier k) := by
  subst h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.natAddEmb k) f
    (Fin.natAddEmb k).injective f.injective
  have hf : (Fin.natAddEmb k).trans σ.toEmbedding = f := Function.Embedding.ext hσ
  have hmap : M.map f x = M.map σ.toEmbedding (M.map (Fin.natAddEmb k) x) := by
    rw [← hf, M.map_comp_apply]
  rw [hmap]
  let e := Ideal.quotientEquiv (M.elemAnnihilator (M.map (Fin.natAddEmb k) x))
    (M.elemAnnihilator (M.map σ.toEmbedding (M.map (Fin.natAddEmb k) x)))
    (A.permEquiv σ).toRingEquiv (elemAnnihilator_perm_map M σ (M.map (Fin.natAddEmb k) x)).symm
  exact (ringKrullDim_eq_of_ringEquiv e).symm

/-- For a finite generating set `S` of `M`, once `n ≥ S.sup Sigma.fst`, `M.krullDim n` equals the
supremum over `p = ⟨m, x⟩ ∈ S` of the quotient Krull dimensions of the shifted element-annihilator
$\mathrm{FI}$-ideals at degree `n - m`. -/
theorem krullDim_eq_iSup_elemAnnihilatorShift (M : Mod.{u, v, w} A)
    {S : Finset (Σ m, M.obj m)}
    (hS : ∀ n, Submodule.span (A.obj n)
      {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y} = ⊤)
    {n : ℕ} (hn : S.sup Sigma.fst ≤ n) :
    M.krullDim n =
      ⨆ p ∈ S, ringKrullDim (((A.shift p.1).obj (n - p.1)) ⧸
        (M.elemAnnihilatorShiftFIIdeal p.2).carrier (n - p.1)) := by
  classical
  rw [krullDim_def, M.annihilator_eq_iInf_elemAnnihilator hS n, ringKrullDim_quotient_biInf]
  refine iSup_congr fun p ↦ iSup_congr fun hp ↦ ?_
  have hpn : p.1 ≤ n := (Finset.le_sup (f := Sigma.fst) hp).trans hn
  have : Nonempty (Fin p.1 ↪ Fin n) := ⟨Fin.castLEEmb hpn⟩
  rw [ringKrullDim_quotient_iInf]
  have hconst : ∀ f : Fin p.1 ↪ Fin n,
      ringKrullDim (A.obj n ⧸ M.elemAnnihilator (M.map f p.2)) =
        ringKrullDim (((A.shift p.1).obj (n - p.1)) ⧸
          (M.elemAnnihilatorShiftFIIdeal p.2).carrier (n - p.1)) :=
    fun f ↦ ringKrullDim_elemAnnihilator_map_eq M (Nat.sub_add_cancel hpn) f p.2
  simp_rw [hconst, ciSup_const]

end Reduction

/-! ### 4. Eventual Maximum of Finitely Many Affine-Linear / `⊥` Branches -/

section AffineSup

private lemma int_affine_le_of_lt {A₁ A₂ : ℕ} {B₁ B₂ : ℤ} {n : ℕ}
    (hlt : A₁ < A₂) (hn : (B₁ - B₂).toNat ≤ n) :
    (A₁ : ℤ) * (n : ℤ) + B₁ ≤ (A₂ : ℤ) * (n : ℤ) + B₂ := by
  have hdiff : (1 : ℤ) ≤ (A₂ : ℤ) - (A₁ : ℤ) := by omega
  have hmul : (n : ℤ) ≤ ((A₂ : ℤ) - (A₁ : ℤ)) * (n : ℤ) := by
    simpa [one_mul] using Int.mul_le_mul_of_nonneg_right hdiff (Int.natCast_nonneg n)
  have hB : B₁ - B₂ ≤ (n : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast hn)
  rw [sub_mul] at hmul; omega

private lemma eventually_bot_or_linear_sup {g₁ g₂ : ℕ → WithBot ℕ∞}
    (h₁ : (∃ N : ℕ, ∀ n ≥ N, g₁ n = ⊥) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        ∃ k : ℕ, g₁ n = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B)
    (h₂ : (∃ N : ℕ, ∀ n ≥ N, g₂ n = ⊥) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        ∃ k : ℕ, g₂ n = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B) :
    (∃ N : ℕ, ∀ n ≥ N, g₁ n ⊔ g₂ n = ⊥) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        ∃ k : ℕ, g₁ n ⊔ g₂ n = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B := by
  rcases h₁ with ⟨N₁, hN₁⟩ | ⟨A₁, B₁, N₁, hN₁⟩ <;>
    rcases h₂ with ⟨N₂, hN₂⟩ | ⟨A₂, B₂, N₂, hN₂⟩
  · exact Or.inl ⟨max N₁ N₂, fun n hn ↦ by
      rw [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn), bot_sup_eq]⟩
  · refine Or.inr ⟨A₂, B₂, max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨k, hk, heq⟩ := hN₂ n ((le_max_right _ _).trans hn)
    exact ⟨k, by rw [hN₁ n ((le_max_left _ _).trans hn), bot_sup_eq, hk], heq⟩
  · refine Or.inr ⟨A₁, B₁, max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨k, hk, heq⟩ := hN₁ n ((le_max_left _ _).trans hn)
    exact ⟨k, by rw [hN₂ n ((le_max_right _ _).trans hn), sup_bot_eq, hk], heq⟩
  · right
    rcases lt_trichotomy A₁ A₂ with hlt | rfl | hgt
    · refine ⟨A₂, B₂, max (max N₁ N₂) (B₁ - B₂).toNat, fun n hn ↦ ?_⟩
      obtain ⟨k₁, hk₁, heq₁⟩ := hN₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
      obtain ⟨k₂, hk₂, heq₂⟩ := hN₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
      have hle := int_affine_le_of_lt hlt ((le_max_right _ _).trans hn)
      exact ⟨k₂, by rw [hk₁, hk₂, sup_eq_right]; exact_mod_cast (by omega : k₁ ≤ k₂), heq₂⟩
    · by_cases hB : B₁ ≤ B₂
      · refine ⟨A₁, B₂, max N₁ N₂, fun n hn ↦ ?_⟩
        obtain ⟨k₁, hk₁, heq₁⟩ := hN₁ n ((le_max_left _ _).trans hn)
        obtain ⟨k₂, hk₂, heq₂⟩ := hN₂ n ((le_max_right _ _).trans hn)
        exact ⟨k₂, by rw [hk₁, hk₂, sup_eq_right]; exact_mod_cast (by omega : k₁ ≤ k₂), heq₂⟩
      · refine ⟨A₁, B₁, max N₁ N₂, fun n hn ↦ ?_⟩
        obtain ⟨k₁, hk₁, heq₁⟩ := hN₁ n ((le_max_left _ _).trans hn)
        obtain ⟨k₂, hk₂, heq₂⟩ := hN₂ n ((le_max_right _ _).trans hn)
        exact ⟨k₁, by rw [hk₁, hk₂, sup_eq_left]; exact_mod_cast (by omega : k₂ ≤ k₁), heq₁⟩
    · refine ⟨A₁, B₁, max (max N₁ N₂) (B₂ - B₁).toNat, fun n hn ↦ ?_⟩
      obtain ⟨k₁, hk₁, heq₁⟩ := hN₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
      obtain ⟨k₂, hk₂, heq₂⟩ := hN₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
      have hle := int_affine_le_of_lt hgt ((le_max_right _ _).trans hn)
      exact ⟨k₁, by rw [hk₁, hk₂, sup_eq_left]; exact_mod_cast (by omega : k₂ ≤ k₁), heq₁⟩

private lemma eventually_bot_or_linear_biSup {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → WithBot ℕ∞)
    (hf : ∀ i ∈ s,
      (∃ N : ℕ, ∀ n ≥ N, f i n = ⊥) ∨
        ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
          ∃ k : ℕ, f i n = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B) :
    (∃ N : ℕ, ∀ n ≥ N, (⨆ i ∈ s, f i n) = ⊥) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        ∃ k : ℕ, (⨆ i ∈ s, f i n) = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl ⟨0, fun _ _ ↦ by simp⟩
  | @insert a t hat ih =>
    have hstep := eventually_bot_or_linear_sup
      (hf a (Finset.mem_insert_self a t))
      (ih fun i hit ↦ hf i (Finset.mem_insert_of_mem hit))
    simp only [Finset.iSup_insert]
    exact hstep

end AffineSup

/-! ### 5. Eventual Linearity for Shifted $\mathrm{FI}$-Ideals of `piTensorPower K d` -/

section ShiftedFIIdeal

private def shiftOrderEmb (m : ℕ) {n₁ n₂ : ℕ} (g : Fin n₁ ↪o Fin n₂) :
    Fin (n₁ + m) ↪o Fin (n₂ + m) where
  toEmbedding := FISet.shiftEmb m g.toEmbedding
  map_rel_iff' {x y} := by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) x <;>
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) y <;>
      simp only [FISet.shiftEmb_castAdd, FISet.shiftEmb_natAdd,
        Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
    · exact g.le_iff_le
    · exact iff_of_true (by omega) (by omega)
    · exact iff_of_false (by omega) (by omega)
    · omega

private def lexShiftOrderEmb (d m : ℕ) {n₁ n₂ : ℕ} (g : Fin n₁ ↪o Fin n₂) :
    Lex (Fin d × Fin (n₁ + m)) ↪o Lex (Fin d × Fin (n₂ + m)) where
  toFun p := toLex ((ofLex p).1, shiftOrderEmb m g (ofLex p).2)
  inj' p q h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (toLex.injective h)
    exact ofLex.injective (Prod.ext h1 ((shiftOrderEmb m g).injective h2))
  map_rel_iff' {p q} := by
    change toLex ((ofLex p).1, shiftOrderEmb m g (ofLex p).2) ≤
      toLex ((ofLex q).1, shiftOrderEmb m g (ofLex q).2) ↔ p ≤ q
    rw [Prod.Lex.le_iff, Prod.Lex.le_iff]
    simp [(shiftOrderEmb m g).le_iff_le]

private def varHeadPart {d m n : ℕ} (w : Fin n → Finset (Fin d)) :
    Finset (Lex (Fin d × Fin (n + m))) :=
  Finset.univ.biUnion fun i : Fin n ↦
    (w i).map ⟨fun a ↦ toLex (a, Fin.castAdd m i), fun _ _ h ↦
      (Prod.ext_iff.mp (toLex.injective h)).1⟩

private def varTailPart {d m n : ℕ} (S_tail : Finset (Fin d × Fin m)) :
    Finset (Lex (Fin d × Fin (n + m))) :=
  S_tail.map ⟨fun p ↦ toLex (p.1, Fin.natAdd n p.2), fun p q h ↦ by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (toLex.injective h)
    exact Prod.ext h1 (Fin.ext (by
      have := congrArg Fin.val h2; simp only [Fin.val_natAdd] at this; omega))⟩

private lemma disjoint_varHeadPart_varTailPart {d m n : ℕ}
    (w : Fin n → Finset (Fin d)) (S_tail : Finset (Fin d × Fin m)) :
    Disjoint (varHeadPart (m := m) w) (varTailPart (n := n) S_tail) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [varHeadPart, varTailPart, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_map] at hp₁ hp₂
  obtain ⟨i, a, _, rfl⟩ := hp₁
  obtain ⟨⟨b, j⟩, _, hEq⟩ := hp₂
  have h2 := congrArg (fun x : Fin d × Fin (n + m) ↦ x.2.val) (toLex.injective hEq)
  simp only [Fin.val_natAdd, Fin.val_castAdd] at h2
  omega

private def varSet {d m n : ℕ} (S_tail : Finset (Fin d × Fin m))
    (w : Fin n → Finset (Fin d)) : Finset (Lex (Fin d × Fin (n + m))) :=
  (varHeadPart w).disjUnion (varTailPart S_tail) (disjoint_varHeadPart_varTailPart w S_tail)

private lemma card_varSet {d m n : ℕ} (S_tail : Finset (Fin d × Fin m))
    (w : Fin n → Finset (Fin d)) :
    (varSet S_tail w).card = (∑ i : Fin n, (w i).card) + S_tail.card := by
  rw [varSet, Finset.card_disjUnion, varHeadPart, Finset.card_biUnion]
  · simp [varTailPart]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_map] at hp₁ hp₂
    obtain ⟨a, _, rfl⟩ := hp₁
    obtain ⟨b, _, hEq⟩ := hp₂
    have h2 := congrArg (fun x : Fin d × Fin (n + m) ↦ x.2.val) (toLex.injective hEq)
    simp only [Fin.val_castAdd] at h2
    exact hij (Fin.ext h2.symm)

private lemma mem_varSet_iff {d m n : ℕ} (S_tail : Finset (Fin d × Fin m))
    (w : Fin n → Finset (Fin d)) (p : Lex (Fin d × Fin (n + m))) :
    p ∈ varSet S_tail w ↔
      (∃ i a, a ∈ w i ∧ p = toLex (a, Fin.castAdd m i)) ∨
        (∃ a j, (a, j) ∈ S_tail ∧ p = toLex (a, Fin.natAdd n j)) := by
  simp only [varSet, Finset.mem_disjUnion, varHeadPart, varTailPart, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_map, Prod.exists]
  exact or_congr (exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)
    (exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)

private lemma exists_varSet_eq {d m n : ℕ} (S : Finset (Lex (Fin d × Fin (n + m)))) :
    ∃ (S_tail : Finset (Fin d × Fin m)) (w : Fin n → Finset (Fin d)),
      varSet S_tail w = S := by
  classical
  refine ⟨Finset.univ.filter fun p : Fin d × Fin m ↦ toLex (p.1, Fin.natAdd n p.2) ∈ S,
    fun i ↦ Finset.univ.filter fun a : Fin d ↦ toLex (a, Fin.castAdd m i) ∈ S, ?_⟩
  ext p
  rcases toLex.surjective p with ⟨⟨a, k⟩, rfl⟩
  rw [mem_varSet_iff]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · constructor
    · rintro (⟨i', a', ha', hEq⟩ | ⟨a', j', _, hEq⟩)
      · obtain ⟨ha, hiEq⟩ := Prod.ext_iff.mp (toLex.injective hEq)
        have hi : i = i' := Fin.ext (by
          have := congrArg Fin.val hiEq; simp only [Fin.val_castAdd] at this; exact this)
        subst ha; subst hi; exact (Finset.mem_filter.mp ha').2
      · have h2 := congrArg (fun x : Fin d × Fin (n + m) ↦ x.2.val) (toLex.injective hEq)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h2; omega
    · intro hp
      exact Or.inl ⟨i, a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩, rfl⟩
  · constructor
    · rintro (⟨i', a', _, hEq⟩ | ⟨a', j', hj', hEq⟩)
      · have h2 := congrArg (fun x : Fin d × Fin (n + m) ↦ x.2.val) (toLex.injective hEq)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h2; omega
      · obtain ⟨ha, hjEq⟩ := Prod.ext_iff.mp (toLex.injective hEq)
        have hj : j = j' := Fin.ext (by
          have := congrArg Fin.val hjEq; simp only [Fin.val_natAdd] at this; omega)
        subst ha; subst hj; exact (Finset.mem_filter.mp hj').2
    · intro hp
      exact Or.inr ⟨a, j, Finset.mem_filter.mpr ⟨Finset.mem_univ (a, j), hp⟩, rfl⟩

private lemma lexShiftOrderEmb_mem_varSet {d m n₁ n₂ : ℕ} (g : Fin n₁ ↪o Fin n₂)
    (S_tail : Finset (Fin d × Fin m)) {w₁ : Fin n₁ → Finset (Fin d)}
    {w₂ : Fin n₂ → Finset (Fin d)} (hw : ∀ i, w₁ i ⊆ w₂ (g i))
    {p : Lex (Fin d × Fin (n₁ + m))} (hp : p ∈ varSet S_tail w₁) :
    lexShiftOrderEmb d m g p ∈ varSet S_tail w₂ := by
  rw [mem_varSet_iff] at hp ⊢
  rcases hp with ⟨i, a, ha, rfl⟩ | ⟨a, j, hj, rfl⟩
  · exact Or.inl ⟨g i, a, hw i ha, by simp [lexShiftOrderEmb, shiftOrderEmb]⟩
  · exact Or.inr ⟨a, j, hj, by simp [lexShiftOrderEmb, shiftOrderEmb]⟩

private lemma eventually_bot_or_linear_ringKrullDim_shift_piTensorPower
    {K : Type u} [Field K] (d m : ℕ) (I : FIIdeal ((FIAlgebra.piTensorPower K d).shift m)) :
    (∃ N : ℕ, ∀ n ≥ N,
        ringKrullDim (((FIAlgebra.piTensorPower K d).shift m).obj n ⧸ I.carrier n) = ⊥) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        ∃ k : ℕ,
          ringKrullDim (((FIAlgebra.piTensorPower K d).shift m).obj n ⧸ I.carrier n) =
            (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B := by
  classical
  let eLex (n : ℕ) : MvPolynomial (Fin d × Fin (n + m)) K ≃ₐ[K]
      MvPolynomial (Lex (Fin d × Fin (n + m))) K :=
    MvPolynomial.renameEquiv K toLex
  let J (n : ℕ) : Ideal (MvPolynomial (Lex (Fin d × Fin (n + m))) K) :=
    Ideal.map (eLex n).toRingHom (I.carrier n)
  let AvoidsInit (n : ℕ) (S : Finset (Lex (Fin d × Fin (n + m)))) : Prop :=
    ∀ α : Lex (Fin d × Fin (n + m)) →₀ ℕ,
      (α.support : Set (Lex (Fin d × Fin (n + m)))) ⊆ S →
      MvPolynomial.monomial α (1 : K) ∉
        (MonomialOrder.degLex : MonomialOrder (Lex (Fin d × Fin (n + m)))).initialIdeal (J n)
  have hdim_eq : ∀ n,
      ringKrullDim (((FIAlgebra.piTensorPower K d).shift m).obj n ⧸ I.carrier n) =
        ⨆ S_tail : Finset (Fin d × Fin m),
          ⨆ (w : Fin n → Finset (Fin d)) (_ : AvoidsInit n (varSet S_tail w)),
            (((∑ i : Fin n, (w i).card) + S_tail.card : ℕ) : WithBot ℕ∞) := by
    intro n
    have h1 : ringKrullDim (((FIAlgebra.piTensorPower K d).shift m).obj n ⧸ I.carrier n) =
        ringKrullDim (MvPolynomial (Lex (Fin d × Fin (n + m))) K ⧸ J n) :=
      ringKrullDim_eq_of_ringEquiv
        (Ideal.quotientEquiv (I.carrier n) (J n) (eLex n).toRingEquiv rfl)
    rw [h1, ← MonomialOrder.ringKrullDim_quotient_initialIdeal_degLex_eq (J n),
      MonomialOrder.ringKrullDim_quotient_initialIdeal_eq_iSup]
    refine le_antisymm (iSup₂_le fun S hS ↦ ?_) (iSup_le fun S_tail ↦ iSup₂_le fun w hw ↦ ?_)
    · obtain ⟨S_tail, w, rfl⟩ := exists_varSet_eq S
      rw [card_varSet]
      exact le_iSup_of_le S_tail (le_iSup₂_of_le w hS le_rfl)
    · rw [← card_varSet S_tail w]
      exact le_iSup₂_of_le (varSet S_tail w) hw le_rfl
  have hJ_map : ∀ {n₁ n₂ : ℕ} (g : Fin n₁ ↪o Fin n₂),
      Ideal.map (MvPolynomial.rename (lexShiftOrderEmb d m g)).toRingHom (J n₁) ≤ J n₂ := by
    intro n₁ n₂ g
    have hcomm : ∀ p : MvPolynomial (Fin d × Fin (n₁ + m)) K,
        MvPolynomial.rename (lexShiftOrderEmb d m g) (eLex n₁ p) =
          eLex n₂ (((FIAlgebra.piTensorPower K d).shift m).map g.toEmbedding p) := fun p ↦ by
      change MvPolynomial.rename (lexShiftOrderEmb d m g) (MvPolynomial.rename toLex p) =
        MvPolynomial.rename toLex
          (MvPolynomial.rename (Prod.map id (FISet.shiftEmb m g.toEmbedding)) p)
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_
    change MvPolynomial.rename (lexShiftOrderEmb d m g) (eLex n₁ p) ∈ J n₂
    rw [hcomm p]
    exact Ideal.mem_map_of_mem _ (I.map_mem g.toEmbedding hp)
  have hinit_map : ∀ {n₁ n₂ : ℕ} (g : Fin n₁ ↪o Fin n₂)
      (α : Lex (Fin d × Fin (n₁ + m)) →₀ ℕ),
      MvPolynomial.monomial α (1 : K) ∈
          (MonomialOrder.degLex : MonomialOrder _).initialIdeal (J n₁) →
        MvPolynomial.monomial (α.mapDomain (lexShiftOrderEmb d m g)) (1 : K) ∈
          (MonomialOrder.degLex : MonomialOrder _).initialIdeal (J n₂) := by
    intro n₁ n₂ g α hα
    have hle := (MonomialOrder.map_rename_initialIdeal_degLex_le (lexShiftOrderEmb d m g)
      (J n₁)).trans (MonomialOrder.initialIdeal_mono (hJ_map g))
    have hmem := hle (Ideal.mem_map_of_mem _ hα)
    simpa [MvPolynomial.rename_monomial] using hmem
  let branch (S_tail : Finset (Fin d × Fin m)) (n : ℕ) : WithBot ℕ∞ :=
    ⨆ (w : Fin n → Finset (Fin d)) (_ : AvoidsInit n (varSet S_tail w)),
      (((∑ i : Fin n, (w i).card) + S_tail.card : ℕ) : WithBot ℕ∞)
  have hbranch : ∀ S_tail ∈ (Finset.univ : Finset (Finset (Fin d × Fin m))),
      (∃ N : ℕ, ∀ n ≥ N, branch S_tail n = ⊥) ∨
        ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
          ∃ k : ℕ, branch S_tail n = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B := by
    intro S_tail _
    let U : ∀ n : ℕ, Set (Fin n → Finset (Fin d)) :=
      fun n ↦ { w | ¬ AvoidsInit n (varSet S_tail w) }
    have hU : ∀ {n₁ n₂ : ℕ} (u : Fin n₁ → Finset (Fin d)) (v : Fin n₂ → Finset (Fin d))
        (g : Fin n₁ ↪o Fin n₂), u ∈ U n₁ → (∀ i, u i ≤ v (g i)) → v ∈ U n₂ := by
      intro n₁ n₂ u v g hu huv hv
      refine hu fun α hα hmem ↦ hv (α.mapDomain (lexShiftOrderEmb d m g)) ?_
        (hinit_map g α hmem)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
      exact lexShiftOrderEmb_mem_varSet g S_tail huv (hα hp)
    rcases SubwordAvoidance.eventually_empty_or_linear_max_weight_orderEmbedding_nat hU
        Finset.card with ⟨N, hN⟩ | ⟨A, B, N, hlin⟩
    · refine Or.inl ⟨N, fun n hn ↦ ?_⟩
      dsimp only [branch]
      rw [eq_bot_iff]
      exact iSup₂_le fun w hw ↦ absurd hw (hN n hn w)
    · refine Or.inr ⟨A, ((B + S_tail.card : ℕ) : ℤ), N, fun n hn ↦ ?_⟩
      obtain ⟨⟨w₀, hw₀_not, hw₀_wt⟩, hub⟩ := hlin n hn
      have hw₀ : AvoidsInit n (varSet S_tail w₀) := Classical.not_not.mp hw₀_not
      refine ⟨A * n + (B + S_tail.card), ?_, by push_cast; ring⟩
      dsimp only [branch]
      refine le_antisymm (iSup₂_le fun w hw ↦ ?_) ?_
      · have hle : ∑ i : Fin n, (w i).card ≤ A * n + B := hub w fun hmem ↦ hmem hw
        exact_mod_cast (by omega : (∑ i : Fin n, (w i).card) + S_tail.card ≤
          A * n + (B + S_tail.card))
      · refine le_iSup₂_of_le w₀ hw₀ ?_
        exact_mod_cast (by omega : A * n + (B + S_tail.card) ≤
          (∑ i : Fin n, (w₀ i).card) + S_tail.card)
  have hcomb := eventually_bot_or_linear_biSup
    (Finset.univ : Finset (Finset (Fin d × Fin m))) branch hbranch
  have heq_sup : ∀ n,
      ringKrullDim (((FIAlgebra.piTensorPower K d).shift m).obj n ⧸ I.carrier n) =
        ⨆ S_tail ∈ (Finset.univ : Finset (Finset (Fin d × Fin m))), branch S_tail n := by
    intro n; rw [hdim_eq n]; simp [branch]
  simpa only [← heq_sup] using hcomb

end ShiftedFIIdeal

/-! ### 6. Nagel's Krull Dimension Linearity Theorem and Sharp Characterization -/

section NagelTheorem

/-- **Nagel's Krull Dimension Linearity Theorem (Dichotomy Form).**
For any finitely generated $\mathrm{FI}$-module $M$ over `FIAlgebra.piTensorPower K d` ($K$ a
field), either $M_n$ is eventually trivial ($\dim M_n = \bot$) or there exist $A \in \mathbb{N}$,
$B \in \mathbb{Z}$, and $N \in \mathbb{N}$ such that for all $n \ge N$, $M_n$ is nontrivial and
`M.krullDim n` is the natural number $A n + B$. -/
theorem eventually_subsingleton_or_linear_krullDim_piTensorPower
    {K : Type u} [Field K] {d : ℕ}
    {M : FIAlgebra.Mod.{u, u, w} (FIAlgebra.piTensorPower K d)}
    (hM : M.IsFinitelyGenerated) :
    (∃ N : ℕ, ∀ n ≥ N, Subsingleton (M.obj n) ∧ M.krullDim n = ⊥) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        Nontrivial (M.obj n) ∧ ∃ k : ℕ, M.krullDim n = (k : WithBot ℕ∞) ∧
          (k : ℤ) = (A : ℤ) * (n : ℤ) + B := by
  obtain ⟨S, hS⟩ := hM
  let f : (Σ m, M.obj m) → ℕ → WithBot ℕ∞ := fun p n ↦
    ringKrullDim ((((FIAlgebra.piTensorPower K d).shift p.1).obj (n - p.1)) ⧸
      (M.elemAnnihilatorShiftFIIdeal p.2).carrier (n - p.1))
  have hf : ∀ p ∈ S,
      (∃ N : ℕ, ∀ n ≥ N, f p n = ⊥) ∨
        ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
          ∃ k : ℕ, f p n = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B := by
    intro p _
    rcases eventually_bot_or_linear_ringKrullDim_shift_piTensorPower d p.1
        (M.elemAnnihilatorShiftFIIdeal p.2) with ⟨N, hN⟩ | ⟨A, B, N, hlin⟩
    · exact Or.inl ⟨N + p.1, fun n hn ↦ hN (n - p.1) (by omega)⟩
    · refine Or.inr ⟨A, B - (A : ℤ) * (p.1 : ℤ), N + p.1, fun n hn ↦ ?_⟩
      obtain ⟨k, hk, heq⟩ := hlin (n - p.1) (by omega)
      refine ⟨k, hk, ?_⟩
      rw [Nat.cast_sub (by omega : p.1 ≤ n), mul_sub] at heq
      omega
  let N₀ : ℕ := S.sup Sigma.fst
  rcases eventually_bot_or_linear_biSup S f hf with ⟨N₁, hN₁⟩ | ⟨A, B, N₁, hN₁⟩
  · refine Or.inl ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    have hbot : M.krullDim n = ⊥ := by
      rw [M.krullDim_eq_iSup_elemAnnihilatorShift hS ((le_max_left _ _).trans hn)]
      exact hN₁ n ((le_max_right _ _).trans hn)
    exact ⟨(M.krullDim_eq_bot_iff n).mp hbot, hbot⟩
  · refine Or.inr ⟨A, B, max N₀ N₁, fun n hn ↦ ?_⟩
    obtain ⟨k, hk, heq⟩ := hN₁ n ((le_max_right _ _).trans hn)
    have hdim : M.krullDim n = (k : WithBot ℕ∞) := by
      rw [M.krullDim_eq_iSup_elemAnnihilatorShift hS ((le_max_left _ _).trans hn)]
      exact hk
    exact ⟨(M.krullDim_ne_bot_iff n).mp (hdim ▸ WithBot.coe_ne_bot), k, hdim, heq⟩

/-- **Nagel's Krull Dimension Linearity Theorem** under non-eventual vanishing: if a finitely
generated $\mathrm{FI}$-module $M$ over `FIAlgebra.piTensorPower K d` is nontrivial in arbitrarily
large degrees, then `M.krullDim n` is eventually a finite affine-linear function `A * n + B`. -/
theorem eventually_linear_krullDim_piTensorPower_of_frequently_nontrivial
    {K : Type u} [Field K] {d : ℕ}
    {M : FIAlgebra.Mod.{u, u, w} (FIAlgebra.piTensorPower K d)}
    (hM : M.IsFinitelyGenerated) (hne : ∀ N : ℕ, ∃ n ≥ N, Nontrivial (M.obj n)) :
    ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
      Nontrivial (M.obj n) ∧ ∃ k : ℕ, M.krullDim n = (k : WithBot ℕ∞) ∧
        (k : ℤ) = (A : ℤ) * (n : ℤ) + B := by
  rcases eventually_subsingleton_or_linear_krullDim_piTensorPower hM with ⟨N, hN⟩ | hlin
  · obtain ⟨n, hn, hnt⟩ := hne N
    exact absurd (hN n hn).1 (not_subsingleton (M.obj n))
  · exact hlin

/-- **Sharp characterization of eventual finite linear Krull dimension:** a finitely generated
$\mathrm{FI}$-module $M$ over `FIAlgebra.piTensorPower K d` ($K$ a field) has eventually finite
affine-linear module Krull dimension if and only if $M_n$ is nontrivial for arbitrarily large $n$.
-/
theorem eventually_linear_krullDim_piTensorPower_iff
    {K : Type u} [Field K] {d : ℕ}
    {M : FIAlgebra.Mod.{u, u, w} (FIAlgebra.piTensorPower K d)}
    (hM : M.IsFinitelyGenerated) :
    (∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N, ∃ k : ℕ,
        M.krullDim n = (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B) ↔
      ∀ N : ℕ, ∃ n ≥ N, Nontrivial (M.obj n) := by
  refine ⟨fun ⟨_, _, N₀, hN₀⟩ N ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨k, hk, _⟩ := hN₀ (max N₀ N) (le_max_left _ _)
    exact ⟨max N₀ N, le_max_right _ _, (M.krullDim_ne_bot_iff _).mp (hk ▸ WithBot.coe_ne_bot)⟩
  · obtain ⟨A, B, N, hN⟩ := eventually_linear_krullDim_piTensorPower_of_frequently_nontrivial hM hne
    exact ⟨A, B, N, fun n hn ↦ (hN n hn).2⟩

end NagelTheorem

/-! ### 7. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive witness: the regular module over `FIAlgebra.piTensorPower K d` ($K$ a field) has exact
linear module Krull dimension `d * n` in every degree `n`. -/
theorem krullDim_ofSelf_piTensorPower (K : Type u) [Field K] (d n : ℕ) :
    (ofSelf (FIAlgebra.piTensorPower K d)).krullDim n = ((d * n : ℕ) : WithBot ℕ∞) := by
  rw [krullDim_ofSelf]
  change ringKrullDim (MvPolynomial (Fin d × Fin n) K) = ((d * n : ℕ) : WithBot ℕ∞)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]
  simp

/-- For any $\mathrm{FI}$-algebra $A$, `FIAlgebra.degZeroTorsionMod A` has Krull dimension `⊥` in
every positive degree `n ≥ 1`. -/
theorem krullDim_degZeroTorsionMod_of_pos {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R)
    {n : ℕ} (hn : 1 ≤ n) :
    (FIAlgebra.degZeroTorsionMod A).krullDim n = ⊥ :=
  ((FIAlgebra.degZeroTorsionMod A).krullDim_eq_bot_iff n).mpr
    (FIAlgebra.subsingleton_degZeroTorsionMod_of_pos A hn)

/-- **Erratum 6 counterexample:** `FIAlgebra.degZeroTorsionMod (FIAlgebra.piTensorPower K d)` is
finitely generated and nontrivial in degree $0$, yet its module Krull dimension agrees with no
finite affine-linear function $A n + B$ on any tail $n \ge N$. -/
theorem not_eventually_linear_krullDim_degZeroTorsionMod (K : Type u) [Field K] (d : ℕ) :
    ¬ ∃ (A B : ℤ) (N : ℕ), ∀ n ≥ N, ∃ k : ℕ,
      (FIAlgebra.degZeroTorsionMod (FIAlgebra.piTensorPower K d)).krullDim n =
        (k : WithBot ℕ∞) ∧ (k : ℤ) = A * (n : ℤ) + B := by
  rintro ⟨A, B, N, hN⟩
  obtain ⟨k, hk, _⟩ := hN (max N 1) (le_max_left _ _)
  rw [krullDim_degZeroTorsionMod_of_pos _ (le_max_right N 1)] at hk
  exact WithBot.coe_ne_bot hk.symm

/-- Parity-alternating $\mathrm{FI}$-module over $A$: equal to $A_n$ in even degrees and $0$ in odd
degrees, with zero transition maps between distinct degrees. Witnesses that `IsFinitelyGenerated`
cannot be dropped from Nagel's Krull dimension dichotomy. -/
def evenParityMod {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R) : Mod.{u, v, v} A where
  obj n := A.obj n ⧸ if n % 2 = 0 then (⊥ : Ideal (A.obj n)) else ⊤
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  map {m n} f :=
    if h : m = n then
      h ▸ (Ideal.Quotient.liftₐ (if m % 2 = 0 then (⊥ : Ideal (A.obj m)) else ⊤)
        ((Ideal.Quotient.mkₐ R _).comp (A.map (h ▸ f)))
        fun _ ha ↦ by
          rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          split_ifs at ha ⊢
          · rw [Submodule.mem_bot] at ha ⊢; rw [ha, map_zero]
          · exact Submodule.mem_top).toAddMonoidHom
    else 0
  map_smul {m n} f a x := by
    by_cases h : m = n
    · subst h; refine Quotient.inductionOn' x fun r ↦ ?_
      dsimp only; simp only [↓reduceDIte]
      change Ideal.Quotient.mk _ (A.map f (a * r)) = A.map f a • Ideal.Quotient.mk _ (A.map f r)
      rw [map_mul]; rfl
    · simp [h]
  map_id n := by
    ext x; refine Quotient.inductionOn' x fun r ↦ ?_
    dsimp only; simp only [↓reduceDIte]
    change Ideal.Quotient.mk _ (A.map (Function.Embedding.refl (Fin n)) r) = Ideal.Quotient.mk _ r
    rw [A.map_id_apply]
  map_comp {k m n} g f := by
    have hkm : k ≤ m := Fin.le_of_embedding f
    have hmn : m ≤ n := Fin.le_of_embedding g
    by_cases hkn : k = n
    · have h1 : k = m := by omega
      have h2 : m = n := by omega
      subst h1; subst h2; ext x; refine Quotient.inductionOn' x fun r ↦ ?_
      dsimp only; simp only [↓reduceDIte]
      change Ideal.Quotient.mk _ (A.map (f.trans g) r) =
        Ideal.Quotient.mk _ (A.map g (A.map f r))
      rw [A.map_comp_apply]
    · ext x
      rcases (by omega : k ≠ m ∨ m ≠ n) with h1 | h2 <;> simp [*]

@[simp, grind =] lemma evenParityMod_obj {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R)
    (n : ℕ) :
    (evenParityMod A).obj n = (A.obj n ⧸ if n % 2 = 0 then (⊥ : Ideal (A.obj n)) else ⊤) := rfl

@[simp, grind =] lemma evenParityMod_map_of_ne {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R)
    {m n : ℕ} (h : m ≠ n) (f : Fin m ↪ Fin n) : (evenParityMod A).map f = 0 := dite_eq_right h

@[grind =] lemma evenParityMod_map_self_mk {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R)
    {n : ℕ} (f : Fin n ↪ Fin n) (x : A.obj n) :
    (evenParityMod A).map f
      (Ideal.Quotient.mk (if n % 2 = 0 then (⊥ : Ideal (A.obj n)) else ⊤) x) =
      Ideal.Quotient.mk (if n % 2 = 0 then (⊥ : Ideal (A.obj n)) else ⊤) (A.map f x) := by
  dsimp only [evenParityMod]; simp only [↓reduceDIte]; rfl

@[simp, grind =] lemma annihilator_evenParityMod {R : Type u} [CommRing R]
    (A : FIAlgebra.{u, v} R) (n : ℕ) :
    (evenParityMod A).annihilator n = if n % 2 = 0 then ⊥ else ⊤ := by
  ext a; rw [mem_annihilator_iff]
  set I : Ideal (A.obj n) := if n % 2 = 0 then ⊥ else ⊤
  refine ⟨fun h ↦ ?_, fun ha x ↦ Quotient.inductionOn' x fun r ↦ ?_⟩
  · have h1 := h (Ideal.Quotient.mk I 1)
    change Ideal.Quotient.mk I (a * 1) = 0 at h1
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1; exact h1
  · change Ideal.Quotient.mk I (a * r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ ha)

/-- In every even degree `2 * m`, `evenParityMod (piTensorPower K d)` has Krull dimension
`d * (2 * m)`. -/
theorem krullDim_evenParityMod_even (K : Type u) [Field K] (d m : ℕ) :
    (evenParityMod (FIAlgebra.piTensorPower K d)).krullDim (2 * m) =
      ((d * (2 * m) : ℕ) : WithBot ℕ∞) := by
  rw [krullDim_def, annihilator_evenParityMod, ite_eq_left (by omega : (2 * m) % 2 = 0),
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)]
  change ringKrullDim (MvPolynomial (Fin d × Fin (2 * m)) K) = ((d * (2 * m) : ℕ) : WithBot ℕ∞)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]
  simp

/-- In every odd degree `2 * m + 1`, `evenParityMod A` has Krull dimension `⊥`. -/
theorem krullDim_evenParityMod_odd {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R) (m : ℕ) :
    (evenParityMod A).krullDim (2 * m + 1) = ⊥ := by
  rw [krullDim_def, annihilator_evenParityMod, ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0)]
  exact ringKrullDim_eq_bot_of_subsingleton

/-- Sharpness witness: `evenParityMod (FIAlgebra.piTensorPower K d)` satisfies neither branch of
Nagel's Krull dimension dichotomy. -/
theorem not_eventually_subsingleton_or_linear_krullDim_evenParityMod
    (K : Type u) [Field K] (d : ℕ) :
    ¬ ((∃ N : ℕ, ∀ n ≥ N,
          Subsingleton ((evenParityMod (FIAlgebra.piTensorPower K d)).obj n) ∧
            (evenParityMod (FIAlgebra.piTensorPower K d)).krullDim n = ⊥) ∨
        ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
          Nontrivial ((evenParityMod (FIAlgebra.piTensorPower K d)).obj n) ∧
            ∃ k : ℕ, (evenParityMod (FIAlgebra.piTensorPower K d)).krullDim n =
              (k : WithBot ℕ∞) ∧ (k : ℤ) = (A : ℤ) * (n : ℤ) + B) := by
  rintro (⟨N, hN⟩ | ⟨_, _, N, hN⟩)
  · have hbot := (hN (2 * N) (by omega)).2
    rw [krullDim_evenParityMod_even] at hbot; exact WithBot.coe_ne_bot hbot
  · obtain ⟨_, k, hk, _⟩ := hN (2 * N + 1) (by omega)
    rw [krullDim_evenParityMod_odd] at hk; exact WithBot.coe_ne_bot hk.symm

/-- `evenParityMod (FIAlgebra.piTensorPower K d)` is not finitely generated, showing that finite
generation cannot be dropped from Nagel's Krull dimension linearity theorem. -/
theorem not_isFinitelyGenerated_evenParityMod (K : Type u) [Field K] (d : ℕ) :
    ¬ (evenParityMod (FIAlgebra.piTensorPower K d)).IsFinitelyGenerated :=
  fun hfg ↦ not_eventually_subsingleton_or_linear_krullDim_evenParityMod K d
    (eventually_subsingleton_or_linear_krullDim_piTensorPower hfg)

end Witnesses
end Mod
end FIAlgebra
