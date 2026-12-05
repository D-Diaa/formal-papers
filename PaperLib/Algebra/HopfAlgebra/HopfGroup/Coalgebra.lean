module

public import PaperLib.Algebra.HopfAlgebra.HopfGroup.Algebra
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Turaev Group-Coalgebras, Rota–Baxter Cooperators, and Hopf Group-Coalgebras

This module develops Turaev's $\pi$-graded group-coalgebras (`T`-coalgebras), counital
group-coalgebras, Rota–Baxter cooperators, semi-Hopf group-coalgebras, counital semi-Hopf
group-coalgebras, and Virelizier–Turaev Hopf group-coalgebras over any commutative ring $K$:

1. **Turaev group-coalgebras**: graded coassociativity `PaperLib.HopfGroup.IsGroupCoalgebraComul`,
   `PaperLib.HopfGroup.GroupCoalgebra`, counitality `PaperLib.HopfGroup.IsCounitalGroupCoalgebra`,
   `PaperLib.HopfGroup.CounitalGroupCoalgebra`, neutral-sector coalgebra `neutralCoalgebra`,
   constant and sector realizations, `[Unique π]` equivalence `groupCoalgebraUniqueEquiv`, and
   separation witnesses.
2. **Rota–Baxter cooperators**: `PaperLib.HopfGroup.IsRotaBaxterCooperator`, operator-composition
   form, scalar-identity criterion, rescaling `IsRotaBaxterCooperator.smul`, involutive dual
   cooperator `PaperLib.HopfGroup.cooperatorDual`, and negative identity-map witnesses.
3. **Semi-Hopf and Virelizier–Turaev Hopf group-coalgebras**:
   `PaperLib.HopfGroup.IsComulAlgCompat`, `PaperLib.HopfGroup.SemiHopfGroupCoalgebra`,
   `PaperLib.HopfGroup.CounitalSemiHopfGroupCoalgebra`, `PaperLib.HopfGroup.HopfGroupCoalgebra`,
   antipode uniqueness and anti-multiplicativity, neutral-sector `HopfAlgebra`, constant and
   Sweedler $H_4(K)$ realizations, and the `MonoidAlgebra K (WithOne PUnit)` separation witness
   admitting no antipode.

## Main definitions

- `PaperLib.HopfGroup.IsGroupCoalgebraComul`, `PaperLib.HopfGroup.GroupCoalgebra`,
  `PaperLib.HopfGroup.IsCounitalGroupCoalgebra`, `PaperLib.HopfGroup.CounitalGroupCoalgebra`,
  `PaperLib.HopfGroup.CounitalGroupCoalgebra.neutralCoalgebra`: Turaev group-coalgebras and
  counital group-coalgebras.
- `PaperLib.HopfGroup.constGroupCoalgebra`, `PaperLib.HopfGroup.constCounitalGroupCoalgebra`,
  `PaperLib.HopfGroup.groupCoalgebraUniqueEquiv`, `PaperLib.HopfGroup.sectorGroupCoalgebra`,
  `PaperLib.HopfGroup.sectorCounitalGroupCoalgebra`: constant, singleton, and sector coalgebras.
- `PaperLib.HopfGroup.IsRotaBaxterCooperator`, `PaperLib.HopfGroup.cooperatorDual`: Rota–Baxter
  cooperators and their conjugate duals.
- `PaperLib.HopfGroup.IsComulAlgCompat`, `PaperLib.HopfGroup.SemiHopfGroupCoalgebra`,
  `PaperLib.HopfGroup.CounitalSemiHopfGroupCoalgebra`, `PaperLib.HopfGroup.HopfGroupCoalgebra`,
  `PaperLib.HopfGroup.HopfGroupCoalgebra.neutralHopfAlgebra`,
  `PaperLib.HopfGroup.constHopfGroupCoalgebra`: semi-Hopf and Hopf group-coalgebras.

## Main results

- `PaperLib.HopfGroup.comul_gradeCongr`, `PaperLib.HopfGroup.isCounitalGroupCoalgebra_iff_tmul`,
  `PaperLib.HopfGroup.isCounitalGroupCoalgebra_iff_gradeCongr`,
  `PaperLib.HopfGroup.not_isGroupCoalgebraComul_fin3`: graded comultiplication transport, counit
  equivalences, and non-coassociative separation.
- `PaperLib.HopfGroup.IsRotaBaxterCooperator.smul`,
  `PaperLib.HopfGroup.IsRotaBaxterCooperator.dual`,
  `PaperLib.HopfGroup.not_isRotaBaxterCooperator_zero_id`: rescaling, involutive duality, and
  separation for Rota–Baxter cooperators.
- `PaperLib.HopfGroup.HopfGroupCoalgebra.antipode_unique`,
  `PaperLib.HopfGroup.HopfGroupCoalgebra.antipode_mul`,
  `PaperLib.HopfGroup.not_exists_hopfGroupCoalgebra_monoidAlgebra_withOne`: antipode uniqueness,
  anti-multiplicativity, and antipode obstruction for non-group monoid algebras.

## References

- Vladimir Turaev, *Homotopy field theory in dimension 3 and crossed group-categories*,
  `doi:10.48550/arXiv.math/0005291` (2000).
- Alexis Virelizier, *Hopf group-coalgebras*, Journal of Pure and Applied Algebra **171** (2002),
  75–122, `doi:10.1016/S0022-4049(01)00125-6`.
- Marco Zunino, *Double construction for crossed Hopf coalgebras*, Journal of Algebra **278**
  (2004), 43–75, `doi:10.1016/S0021-8693(04)00222-4`.
- Li Guo, *An Introduction to Rota–Baxter Algebra*, Surveys of Modern Mathematics **4**,
  International Press (2012).
- Susan Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, AMS (1993), `doi:10.1090/cbms/082`.
-/

public section

open scoped TensorProduct

namespace PaperLib.HopfGroup

/-- A graded comultiplication family `Δ : ∀ p q, C (p * q) →ₗ[K] C p ⊗[K] C q` intertwines grade
transports along `hp : p = p'` and `hq : q = q'`. -/
theorem comul_gradeCongr {K π : Type*} [CommRing K] [Mul π] (C : π → Type*)
    [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)] (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q)
    {p p' q q' : π} (hp : p = p') (hq : q = q') (c : C (p * q)) :
    Δ p' q' (gradeCongr (K := K) C (congrArg₂ (· * ·) hp hq) c) =
      TensorProduct.map (gradeCongr (K := K) C hp).toLinearMap
        (gradeCongr (K := K) C hq).toLinearMap (Δ p q c) := by subst hp hq; simp

private lemma comul_gradeCongr_left {K π : Type*} [CommRing K] [Mul π] (C : π → Type*)
    [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)] (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q)
    {p p' : π} (q : π) (hp : p = p') (c : C (p * q)) :
    Δ p' q (gradeCongr (K := K) C (congrArg (· * q) hp) c) =
      (gradeCongr (K := K) C hp).toLinearMap.rTensor (C q) (Δ p q c) := by subst hp; simp

private lemma comul_gradeCongr_right {K π : Type*} [CommRing K] [Mul π] (C : π → Type*)
    [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)] (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q)
    (p : π) {q q' : π} (hq : q = q') (c : C (p * q)) :
    Δ p q' (gradeCongr (K := K) C (congrArg (p * ·) hq) c) =
      (gradeCongr (K := K) C hq).toLinearMap.lTensor (C p) (Δ p q c) := by subst hq; simp

section SemigroupGroupCoalgebra

section Predicates

variable {K π : Type*} [CommRing K] [Semigroup π] (C : π → Type*)
  [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)]

/-- Graded coassociativity predicate for `Δ : ∀ p q, C (p * q) →ₗ[K] C p ⊗[K] C q`. -/
def IsGroupCoalgebraComul (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q) : Prop :=
  ∀ p q t : π, ∀ c : C ((p * q) * t),
    TensorProduct.assoc K (C p) (C q) (C t) ((Δ p q).rTensor (C t) (Δ (p * q) t c)) =
      (Δ q t).lTensor (C p) (Δ p (q * t) (gradeCongr (K := K) C (mul_assoc p q t) c))

/-- Definitional unfolding of `PaperLib.HopfGroup.IsGroupCoalgebraComul`. -/
theorem isGroupCoalgebraComul_def (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q) :
    IsGroupCoalgebraComul C Δ = (∀ p q t : π, ∀ c : C ((p * q) * t),
      TensorProduct.assoc K (C p) (C q) (C t) ((Δ p q).rTensor (C t) (Δ (p * q) t c)) =
        (Δ q t).lTensor (C p) (Δ p (q * t) (gradeCongr (K := K) C (mul_assoc p q t) c))) := by rfl

/-- Equational characterization of `PaperLib.HopfGroup.IsGroupCoalgebraComul`. -/
@[grind =] theorem isGroupCoalgebraComul_iff (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q) :
    IsGroupCoalgebraComul C Δ ↔ ∀ p q t : π, ∀ c : C ((p * q) * t),
      TensorProduct.assoc K (C p) (C q) (C t) ((Δ p q).rTensor (C t) (Δ (p * q) t c)) =
        (Δ q t).lTensor (C p) (Δ p (q * t) (gradeCongr (K := K) C (mul_assoc p q t) c)) := Iff.rfl

/-- The zero graded comultiplication family satisfies `PaperLib.HopfGroup.IsGroupCoalgebraComul`. -/
theorem isGroupCoalgebraComul_zero :
    IsGroupCoalgebraComul (K := K) C (0 : ∀ _ _ : π, _ →ₗ[K] _ ⊗[K] _) := fun _ _ _ _ ↦ by simp

/-- Linear-map composition characterization of `PaperLib.HopfGroup.IsGroupCoalgebraComul`. -/
theorem isGroupCoalgebraComul_iff_comp (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q) :
    IsGroupCoalgebraComul C Δ ↔ ∀ p q t : π,
      (TensorProduct.assoc K (C p) (C q) (C t)).toLinearMap ∘ₗ
          (Δ p q).rTensor (C t) ∘ₗ Δ (p * q) t =
        (Δ q t).lTensor (C p) ∘ₗ Δ p (q * t) ∘ₗ
          (gradeCongr (K := K) C (mul_assoc p q t)).toLinearMap :=
  ⟨fun h p q t ↦ LinearMap.ext (h p q t), fun h p q t c ↦ LinearMap.congr_fun (h p q t) c⟩

end Predicates

/-- Turaev's $\pi$-graded group-coalgebra (`T`-coalgebra) over a commutative ring $K$ and semigroup
$\pi$. -/
@[ext]
structure GroupCoalgebra (K π : Type*) [CommRing K] [Semigroup π] (C : π → Type*)
    [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)] where
  /-- Graded $K$-linear comultiplication $\Delta_{p,q} : C_{pq} \to_K C_p \otimes_K C_q$. -/
  comul : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q
  /-- Graded coassociativity of `comul`. -/
  coassoc' : IsGroupCoalgebraComul C comul

namespace GroupCoalgebra

variable {K π : Type*} [CommRing K] [Semigroup π] {C : π → Type*}
  [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)]

/-- Graded coassociativity for a `PaperLib.HopfGroup.GroupCoalgebra`. -/
theorem coassoc (G : GroupCoalgebra K π C) (p q t : π) (c : C ((p * q) * t)) :
    TensorProduct.assoc K (C p) (C q) (C t) ((G.comul p q).rTensor (C t) (G.comul (p * q) t c)) =
      (G.comul q t).lTensor (C p)
        (G.comul p (q * t) (gradeCongr (K := K) C (_root_.mul_assoc p q t) c)) :=
  G.coassoc' p q t c

/-- Operator-composition form of graded coassociativity for a `PaperLib.HopfGroup.GroupCoalgebra`.
-/
theorem coassoc_comp (G : GroupCoalgebra K π C) (p q t : π) :
    (TensorProduct.assoc K (C p) (C q) (C t)).toLinearMap ∘ₗ
        (G.comul p q).rTensor (C t) ∘ₗ G.comul (p * q) t =
      (G.comul q t).lTensor (C p) ∘ₗ G.comul p (q * t) ∘ₗ
        (gradeCongr (K := K) C (_root_.mul_assoc p q t)).toLinearMap :=
  (isGroupCoalgebraComul_iff_comp C G.comul).mp G.coassoc' p q t

/-- Zero group-coalgebra structure on a $\pi$-graded module family. -/
instance instZero : Zero (GroupCoalgebra K π C) := ⟨⟨0, isGroupCoalgebraComul_zero C⟩⟩

/-- Inhabited instance for `GroupCoalgebra K π C` via the zero comultiplication. -/
instance instInhabited : Inhabited (GroupCoalgebra K π C) := ⟨0⟩

@[simp, grind =] theorem zero_comul (p q : π) : (0 : GroupCoalgebra K π C).comul p q = 0 := by rfl

end GroupCoalgebra

end SemigroupGroupCoalgebra

section MonoidGroupCoalgebra

section CounitalPredicates

variable {K π : Type*} [CommRing K] [Monoid π] (C : π → Type*)
  [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)]

/-- Counitality and graded coassociativity predicate for $\Delta$ and $\varepsilon : C_1 \to_K K$
over a monoid $\pi$. -/
def IsCounitalGroupCoalgebra (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q) (ε : C 1 →ₗ[K] K) :
    Prop :=
  IsGroupCoalgebraComul C Δ ∧
    (∀ p (c : C p), TensorProduct.rid K (C p)
      (ε.lTensor (C p) (Δ p 1 (gradeCongr (K := K) C (mul_one p).symm c))) = c) ∧
    (∀ p (c : C p), TensorProduct.lid K (C p)
      (ε.rTensor (C p) (Δ 1 p (gradeCongr (K := K) C (one_mul p).symm c))) = c)

/-- Definitional unfolding of `PaperLib.HopfGroup.IsCounitalGroupCoalgebra`. -/
theorem isCounitalGroupCoalgebra_def (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q)
    (ε : C 1 →ₗ[K] K) :
    IsCounitalGroupCoalgebra C Δ ε = (IsGroupCoalgebraComul C Δ ∧
      (∀ p (c : C p), TensorProduct.rid K (C p)
        (ε.lTensor (C p) (Δ p 1 (gradeCongr (K := K) C (mul_one p).symm c))) = c) ∧
      (∀ p (c : C p), TensorProduct.lid K (C p)
        (ε.rTensor (C p) (Δ 1 p (gradeCongr (K := K) C (one_mul p).symm c))) = c)) := by rfl

/-- Equational characterization of `PaperLib.HopfGroup.IsCounitalGroupCoalgebra`. -/
@[grind =] theorem isCounitalGroupCoalgebra_iff
    (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q) (ε : C 1 →ₗ[K] K) :
    IsCounitalGroupCoalgebra C Δ ε ↔ IsGroupCoalgebraComul C Δ ∧
      (∀ p (c : C p), TensorProduct.rid K (C p)
        (ε.lTensor (C p) (Δ p 1 (gradeCongr (K := K) C (mul_one p).symm c))) = c) ∧
      (∀ p (c : C p), TensorProduct.lid K (C p)
        (ε.rTensor (C p) (Δ 1 p (gradeCongr (K := K) C (one_mul p).symm c))) = c) := Iff.rfl

/-- Pure-tensor counit characterization of `PaperLib.HopfGroup.IsCounitalGroupCoalgebra`. -/
theorem isCounitalGroupCoalgebra_iff_tmul (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q)
    (ε : C 1 →ₗ[K] K) :
    IsCounitalGroupCoalgebra C Δ ε ↔ IsGroupCoalgebraComul C Δ ∧
      (∀ p (c : C p),
        ε.lTensor (C p) (Δ p 1 (gradeCongr (K := K) C (mul_one p).symm c)) = c ⊗ₜ[K] 1) ∧
      (∀ p (c : C p),
        ε.rTensor (C p) (Δ 1 p (gradeCongr (K := K) C (one_mul p).symm c)) = 1 ⊗ₜ[K] c) := by
  rw [isCounitalGroupCoalgebra_iff]
  exact and_congr Iff.rfl (and_congr
    (forall_congr' fun p ↦ forall_congr' fun _ ↦
      (TensorProduct.rid K (C p)).toEquiv.eq_symm_apply.symm)
    (forall_congr' fun p ↦ forall_congr' fun _ ↦
      (TensorProduct.lid K (C p)).toEquiv.eq_symm_apply.symm))

/-- Target-transported characterization of `PaperLib.HopfGroup.IsCounitalGroupCoalgebra` on $C_{p
\cdot 1}$
and $C_{1 \cdot p}$. -/
theorem isCounitalGroupCoalgebra_iff_gradeCongr (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q)
    (ε : C 1 →ₗ[K] K) :
    IsCounitalGroupCoalgebra C Δ ε ↔ IsGroupCoalgebraComul C Δ ∧
      (∀ p (c : C (p * 1)),
        TensorProduct.rid K (C p) (ε.lTensor (C p) (Δ p 1 c)) =
          gradeCongr (K := K) C (mul_one p) c) ∧
      (∀ p (c : C (1 * p)),
        TensorProduct.lid K (C p) (ε.rTensor (C p) (Δ 1 p c)) =
          gradeCongr (K := K) C (one_mul p) c) := by
  rw [isCounitalGroupCoalgebra_iff]
  refine and_congr Iff.rfl (and_congr ⟨fun hr p c ↦ ?_, fun hr p c ↦ ?_⟩
    ⟨fun hl p c ↦ ?_, fun hl p c ↦ ?_⟩)
  · simpa using hr p (gradeCongr (K := K) C (mul_one p) c)
  · simpa using hr p (gradeCongr (K := K) C (mul_one p).symm c)
  · simpa using hl p (gradeCongr (K := K) C (one_mul p) c)
  · simpa using hl p (gradeCongr (K := K) C (one_mul p).symm c)

end CounitalPredicates

/-- Every counital group-coalgebra comultiplication satisfies
`PaperLib.HopfGroup.IsGroupCoalgebraComul`. -/
theorem IsCounitalGroupCoalgebra.isGroupCoalgebraComul {K π : Type*} [CommRing K] [Monoid π]
    {C : π → Type*} [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)]
    {Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q} {ε : C 1 →ₗ[K] K}
    (h : IsCounitalGroupCoalgebra C Δ ε) : IsGroupCoalgebraComul C Δ := h.1

/-- Counital Turaev group-coalgebra over a commutative ring $K$ and a monoid $\pi$. -/
@[ext]
structure CounitalGroupCoalgebra (K π : Type*) [CommRing K] [Monoid π] (C : π → Type*)
    [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)] extends GroupCoalgebra K π C where
  /-- Neutral-sector counit $\varepsilon : C_1 \to_K K$. -/
  counit : C 1 →ₗ[K] K
  /-- Left counit axiom $(\varepsilon \otimes \mathrm{id}_{C_p})(\Delta_{1,p}(\theta_{p, 1 \cdot p}
  (c))) = 1 \otimes c$. -/
  rTensor_counit' : ∀ (p : π) (c : C p),
    counit.rTensor (C p) (comul 1 p (gradeCongr (K := K) C (one_mul p).symm c)) = 1 ⊗ₜ[K] c
  /-- Right counit axiom $(\mathrm{id}_{C_p} \otimes \varepsilon)(\Delta_{p,1}(\theta_{p, p \cdot 1}
  (c))) = c \otimes 1$. -/
  lTensor_counit' : ∀ (p : π) (c : C p),
    counit.lTensor (C p) (comul p 1 (gradeCongr (K := K) C (mul_one p).symm c)) = c ⊗ₜ[K] 1

namespace CounitalGroupCoalgebra

variable {K π : Type*} [CommRing K] [Monoid π] {C : π → Type*}
  [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)]

@[simp, grind =] theorem rTensor_counit_comul (G : CounitalGroupCoalgebra K π C) (p : π)
    (c : C (1 * p)) :
    G.counit.rTensor (C p) (G.comul 1 p c) = 1 ⊗ₜ[K] gradeCongr (K := K) C (one_mul p) c := by
  simpa using G.rTensor_counit' p (gradeCongr (K := K) C (one_mul p) c)

@[simp, grind =] theorem lTensor_counit_comul (G : CounitalGroupCoalgebra K π C) (p : π)
    (c : C (p * 1)) :
    G.counit.lTensor (C p) (G.comul p 1 c) = gradeCongr (K := K) C (mul_one p) c ⊗ₜ[K] 1 := by
  simpa using G.lTensor_counit' p (gradeCongr (K := K) C (mul_one p) c)

/-- Left unitor form of counitality for a `PaperLib.HopfGroup.CounitalGroupCoalgebra`. -/
theorem lid_rTensor_counit (G : CounitalGroupCoalgebra K π C) (p : π) (c : C p) :
    TensorProduct.lid K (C p)
      (G.counit.rTensor (C p) (G.comul 1 p (gradeCongr (K := K) C (one_mul p).symm c))) = c := by
  simp

/-- Right unitor form of counitality for a `PaperLib.HopfGroup.CounitalGroupCoalgebra`. -/
theorem rid_lTensor_counit (G : CounitalGroupCoalgebra K π C) (p : π) (c : C p) :
    TensorProduct.rid K (C p)
      (G.counit.lTensor (C p) (G.comul p 1 (gradeCongr (K := K) C (mul_one p).symm c))) = c := by
  simp

/-- Unbundled `PaperLib.HopfGroup.IsCounitalGroupCoalgebra` witness extracted from `G`. -/
theorem isCounitalGroupCoalgebra (G : CounitalGroupCoalgebra K π C) :
    IsCounitalGroupCoalgebra C G.comul G.counit :=
  (isCounitalGroupCoalgebra_iff_tmul C G.comul G.counit).mpr
    ⟨G.coassoc', G.lTensor_counit', G.rTensor_counit'⟩

/-- Construct a `PaperLib.HopfGroup.CounitalGroupCoalgebra` from an `IsCounitalGroupCoalgebra`
witness. -/
def ofIsCounitalGroupCoalgebra (Δ : ∀ p q : π, C (p * q) →ₗ[K] C p ⊗[K] C q) (ε : C 1 →ₗ[K] K)
    (h : IsCounitalGroupCoalgebra C Δ ε) : CounitalGroupCoalgebra K π C :=
  let h' := (isCounitalGroupCoalgebra_iff_tmul C Δ ε).mp h
  ⟨⟨Δ, h'.1⟩, ε, h'.2.2, h'.2.1⟩

/-- Induced ordinary $K$-coalgebra structure on the neutral sector $C_1$ of a
`PaperLib.HopfGroup.CounitalGroupCoalgebra`. -/
@[instance_reducible]
def neutralCoalgebra (G : CounitalGroupCoalgebra K π C) : Coalgebra K (C 1) where
  comul := G.comul 1 1 ∘ₗ (gradeCongr (K := K) C (mul_one (1 : π)).symm).toLinearMap
  counit := G.counit
  coassoc := LinearMap.ext fun c ↦ by
    have h11 : (1 : π) * 1 = 1 := mul_one 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_comp,
      LinearMap.lTensor_comp, ← comul_gradeCongr_left, ← comul_gradeCongr_right, gradeCongr_trans]
    simpa only [gradeCongr_trans] using
      G.coassoc 1 1 1 (gradeCongr (K := K) C (h11.symm.trans (congrArg (· * 1) h11.symm)) c)
  rTensor_counit_comp_comul := LinearMap.ext fun _ ↦ by simp
  lTensor_counit_comp_comul := LinearMap.ext fun _ ↦ by simp

/-- Underlying comultiplication of `PaperLib.HopfGroup.CounitalGroupCoalgebra.neutralCoalgebra`. -/
theorem neutralCoalgebra_comul_apply (G : CounitalGroupCoalgebra K π C) (c : C 1) :
    @Coalgebra.comul K (C 1) _ _ _ G.neutralCoalgebra.toCoalgebraStruct c =
      G.comul 1 1 (gradeCongr (K := K) C (mul_one (1 : π)).symm c) := by rfl

/-- Underlying counit of `PaperLib.HopfGroup.CounitalGroupCoalgebra.neutralCoalgebra`. -/
theorem neutralCoalgebra_counit (G : CounitalGroupCoalgebra K π C) :
    @Coalgebra.counit K (C 1) _ _ _ G.neutralCoalgebra.toCoalgebraStruct = G.counit := by rfl

end CounitalGroupCoalgebra

end MonoidGroupCoalgebra

section ConstUniqueAndSectors

/-- Constant Turaev group-coalgebra on `fun _ ↦ D` induced by an ordinary $K$-coalgebra $D$. -/
def constGroupCoalgebra (K π D : Type*) [CommRing K] [Semigroup π] [AddCommGroup D] [Module K D]
    [Coalgebra K D] : GroupCoalgebra K π (fun _ ↦ D) where
  comul _ _ := Coalgebra.comul
  coassoc' _ _ _ _ := by simp

@[simp, grind =] theorem constGroupCoalgebra_comul (K π D : Type*) [CommRing K] [Semigroup π]
    [AddCommGroup D] [Module K D] [Coalgebra K D] (p q : π) :
    (constGroupCoalgebra K π D).comul p q = Coalgebra.comul := by rfl

/-- Constant counital Turaev group-coalgebra on `fun _ ↦ D` induced by a $K$-coalgebra $D$. -/
def constCounitalGroupCoalgebra (K π D : Type*) [CommRing K] [Monoid π] [AddCommGroup D]
    [Module K D] [Coalgebra K D] : CounitalGroupCoalgebra K π (fun _ ↦ D) where
  toGroupCoalgebra := constGroupCoalgebra K π D
  counit := Coalgebra.counit
  rTensor_counit' _ _ := by simp
  lTensor_counit' _ _ := by simp

@[simp, grind =] theorem constCounitalGroupCoalgebra_comul (K π D : Type*) [CommRing K] [Monoid π]
    [AddCommGroup D] [Module K D] [Coalgebra K D] (p q : π) :
    (constCounitalGroupCoalgebra K π D).comul p q = Coalgebra.comul := by rfl

@[simp, grind =] theorem constCounitalGroupCoalgebra_counit (K π D : Type*) [CommRing K] [Monoid π]
    [AddCommGroup D] [Module K D] [Coalgebra K D] :
    (constCounitalGroupCoalgebra K π D).counit = Coalgebra.counit := by rfl

/-- Over `[Unique π]`, `PaperLib.HopfGroup.GroupCoalgebra` on `C` is equivalent to a coassociative
$K$-linear comultiplication on `C default`. -/
def groupCoalgebraUniqueEquiv (K π : Type*) [CommRing K] [Semigroup π] [Unique π] (C : π → Type*)
    [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)] :
    GroupCoalgebra K π C ≃
      { Δ₀ : C default →ₗ[K] C default ⊗[K] C default //
        InfinitesimalBialgebra.IsCoassociativeComul Δ₀ } where
  toFun G :=
    ⟨G.comul default default ∘ₗ
        (gradeCongr (K := K) C (Unique.eq_default (default * default)).symm).toLinearMap, by
      rw [InfinitesimalBialgebra.isCoassociativeComul_iff]
      refine LinearMap.ext fun c ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_comp,
        LinearMap.lTensor_comp, ← comul_gradeCongr_left, ← comul_gradeCongr_right, gradeCongr_trans]
      simpa only [gradeCongr_trans] using
        G.coassoc default default default (gradeCongr (K := K) C (Unique.eq_default _).symm c)⟩
  invFun Δ₀ :=
    { comul := fun p q ↦
        TensorProduct.map (gradeCongr (K := K) C (Unique.eq_default p).symm).toLinearMap
            (gradeCongr (K := K) C (Unique.eq_default q).symm).toLinearMap ∘ₗ
          Δ₀.1 ∘ₗ (gradeCongr (K := K) C (Unique.eq_default (p * q))).toLinearMap
      coassoc' := fun p q t c ↦ by
        obtain rfl : p = default := Unique.eq_default p
        obtain rfl : q = default := Unique.eq_default q
        obtain rfl : t = default := Unique.eq_default t
        let e := fun x : π ↦ gradeCongr (K := K) C (Unique.eq_default x)
        have hL : (TensorProduct.map (e default).symm.toLinearMap (e default).symm.toLinearMap ∘ₗ
              Δ₀.1 ∘ₗ (e (default * default)).toLinearMap).rTensor (C default) ∘ₗ
            TensorProduct.map (e (default * default)).symm.toLinearMap
              (e default).symm.toLinearMap = Δ₀.1.rTensor (C default) :=
          TensorProduct.ext' fun a b ↦ by simp [e]
        have hR : (TensorProduct.map (e default).symm.toLinearMap (e default).symm.toLinearMap ∘ₗ
              Δ₀.1 ∘ₗ (e (default * default)).toLinearMap).lTensor (C default) ∘ₗ
            TensorProduct.map (e default).symm.toLinearMap
              (e (default * default)).symm.toLinearMap = Δ₀.1.lTensor (C default) :=
          TensorProduct.ext' fun a b ↦ by simp [e]
        have h1 := LinearMap.congr_fun hL (Δ₀.1 (e ((default * default) * default) c))
        have h2 := LinearMap.congr_fun hR (Δ₀.1 (e (default * (default * default))
          (gradeCongr (K := K) C (mul_assoc default default default) c)))
        simp only [e, LinearMap.comp_apply, LinearEquiv.coe_coe, gradeCongr_symm,
          gradeCongr_trans] at h1 h2 ⊢
        rw [h1, h2]
        exact LinearMap.congr_fun Δ₀.2
          (gradeCongr (K := K) C (Unique.eq_default ((default * default) * default)) c) }
  left_inv G := by
    ext p q c; obtain rfl := Unique.eq_default p; obtain rfl := Unique.eq_default q; simp
  right_inv Δ₀ := by apply Subtype.ext; ext c; simp

section UniqueAPI

variable {K π : Type*} [CommRing K] [Semigroup π] [Unique π] (C : π → Type*)
  [∀ φ, AddCommGroup (C φ)] [∀ φ, Module K (C φ)]

@[simp, grind =] theorem groupCoalgebraUniqueEquiv_apply (G : GroupCoalgebra K π C)
    (c : C default) : (groupCoalgebraUniqueEquiv K π C G).1 c =
      G.comul default default
        (gradeCongr (K := K) C (Unique.eq_default (default * default)).symm c) := by rfl

@[simp, grind =] theorem groupCoalgebraUniqueEquiv_symm_apply
    (Δ₀ : { Δ₀ : C default →ₗ[K] C default ⊗[K] C default //
      InfinitesimalBialgebra.IsCoassociativeComul Δ₀ }) (p q : π) (c : C (p * q)) :
    ((groupCoalgebraUniqueEquiv K π C).symm Δ₀).comul p q c =
      TensorProduct.map (gradeCongr (K := K) C (Unique.eq_default p).symm).toLinearMap
        (gradeCongr (K := K) C (Unique.eq_default q).symm).toLinearMap
        (Δ₀.1 (gradeCongr (K := K) C (Unique.eq_default (p * q)) c)) := by rfl

end UniqueAPI

/-- Induced `PaperLib.HopfGroup.GroupCoalgebra` on `SectorSpace K π D` for a $K$-coalgebra $D$. -/
noncomputable def sectorGroupCoalgebra (K π D : Type*) [CommRing K] [Semigroup π]
    [AddCommGroup D] [Module K D] [Coalgebra K D] :
    GroupCoalgebra K π (SectorSpace K π D) where
  comul p q :=
    TensorProduct.map (sectorEquiv K π D p).toLinearMap (sectorEquiv K π D q).toLinearMap ∘ₗ
      Coalgebra.comul ∘ₗ (sectorEquiv K π D (p * q)).symm.toLinearMap
  coassoc' p q t x := by
    obtain ⟨d, rfl⟩ := (sectorEquiv K π D ((p * q) * t)).surjective x
    let e := sectorEquiv K π D
    have hL : (TensorProduct.map (e p).toLinearMap (e q).toLinearMap ∘ₗ Coalgebra.comul ∘ₗ
          (e (p * q)).symm.toLinearMap).rTensor (SectorSpace K π D t) ∘ₗ
        TensorProduct.map (e (p * q)).toLinearMap (e t).toLinearMap =
        TensorProduct.map (TensorProduct.map (e p).toLinearMap (e q).toLinearMap)
          (e t).toLinearMap ∘ₗ (Coalgebra.comul (R := K)).rTensor D :=
      TensorProduct.ext' fun a b ↦ by simp [e]
    have hR : (TensorProduct.map (e q).toLinearMap (e t).toLinearMap ∘ₗ Coalgebra.comul ∘ₗ
          (e (q * t)).symm.toLinearMap).lTensor (SectorSpace K π D p) ∘ₗ
        TensorProduct.map (e p).toLinearMap (e (q * t)).toLinearMap =
        TensorProduct.map (e p).toLinearMap
          (TensorProduct.map (e q).toLinearMap (e t).toLinearMap) ∘ₗ
          (Coalgebra.comul (R := K)).lTensor D :=
      TensorProduct.ext' fun a b ↦ by simp [e]
    have hassoc : (TensorProduct.assoc K (SectorSpace K π D p) (SectorSpace K π D q)
          (SectorSpace K π D t)).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map (e p).toLinearMap (e q).toLinearMap)
          (e t).toLinearMap =
        TensorProduct.map (e p).toLinearMap
          (TensorProduct.map (e q).toLinearMap (e t).toLinearMap) ∘ₗ
          (TensorProduct.assoc K D D D).toLinearMap :=
      TensorProduct.ext_threefold fun _ _ _ ↦ rfl
    have s1 := congrArg (TensorProduct.assoc K (SectorSpace K π D p) (SectorSpace K π D q)
      (SectorSpace K π D t)) (LinearMap.congr_fun hL (Coalgebra.comul d))
    have s2 := LinearMap.congr_fun hassoc ((Coalgebra.comul (R := K)).rTensor D (Coalgebra.comul d))
    have s3 := LinearMap.congr_fun hR (Coalgebra.comul d)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at s1 s2 s3
    rw [Coalgebra.coassoc_apply] at s2
    simpa [e] using s1.trans (s2.trans s3.symm)

@[simp, grind =] theorem sectorGroupCoalgebra_comul_sectorElem {K π D : Type*} [CommRing K]
    [Semigroup π] [AddCommGroup D] [Module K D] [Coalgebra K D] (p q : π) (d : D) :
    (sectorGroupCoalgebra K π D).comul p q (sectorElem K π (p * q) d) =
      TensorProduct.map (sectorEquiv K π D p).toLinearMap (sectorEquiv K π D q).toLinearMap
        (Coalgebra.comul d) := by simp [sectorGroupCoalgebra]

/-- Induced `PaperLib.HopfGroup.CounitalGroupCoalgebra` on `SectorSpace K π D` for a $K$-coalgebra
$D$. -/
noncomputable def sectorCounitalGroupCoalgebra (K π D : Type*) [CommRing K] [Monoid π]
    [AddCommGroup D] [Module K D] [Coalgebra K D] :
    CounitalGroupCoalgebra K π (SectorSpace K π D) where
  toGroupCoalgebra := sectorGroupCoalgebra K π D
  counit := Coalgebra.counit ∘ₗ (sectorEquiv K π D 1).symm.toLinearMap
  rTensor_counit' p x := by
    obtain ⟨d, rfl⟩ := (sectorEquiv K π D p).surjective x
    have hr : (Coalgebra.counit ∘ₗ (sectorEquiv K π D 1).symm.toLinearMap).rTensor
          (SectorSpace K π D p) ∘ₗ
        TensorProduct.map (sectorEquiv K π D 1).toLinearMap (sectorEquiv K π D p).toLinearMap =
        (sectorEquiv K π D p).toLinearMap.lTensor K ∘ₗ (Coalgebra.counit (R := K)).rTensor D :=
      TensorProduct.ext' fun a b ↦ by simp
    have h := LinearMap.congr_fun hr (Coalgebra.comul d)
    simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul] at h
    simpa [sectorGroupCoalgebra] using h
  lTensor_counit' p x := by
    obtain ⟨d, rfl⟩ := (sectorEquiv K π D p).surjective x
    have hl : (Coalgebra.counit ∘ₗ (sectorEquiv K π D 1).symm.toLinearMap).lTensor
          (SectorSpace K π D p) ∘ₗ
        TensorProduct.map (sectorEquiv K π D p).toLinearMap (sectorEquiv K π D 1).toLinearMap =
        (sectorEquiv K π D p).toLinearMap.rTensor K ∘ₗ (Coalgebra.counit (R := K)).lTensor D :=
      TensorProduct.ext' fun a b ↦ by simp
    have h := LinearMap.congr_fun hl (Coalgebra.comul d)
    simp only [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul] at h
    simpa [sectorGroupCoalgebra] using h

@[simp, grind =] theorem sectorCounitalGroupCoalgebra_counit_sectorElem {K π D : Type*}
    [CommRing K] [Monoid π] [AddCommGroup D] [Module K D] [Coalgebra K D] (d : D) :
    (sectorCounitalGroupCoalgebra K π D).counit (sectorElem K π 1 d) = Coalgebra.counit d := by
  simp [sectorCounitalGroupCoalgebra]

/-- Separation witness over $\pi = \mathrm{Multiplicative}(\mathrm{Fin}\ 3)$: setting
$\Delta_{p,q} = 0$ at $(1, 2)$ and $\Delta_{p,q}(c) = c \otimes 1$ elsewhere on $C_\varphi = K$
satisfies counitality with $\varepsilon = \mathrm{id}_K$, yet fails `IsGroupCoalgebraComul`. -/
theorem not_isGroupCoalgebraComul_fin3 (K : Type*) [CommRing K] [Nontrivial K] :
    let Δ : ∀ _ _ : Multiplicative (Fin 3), K →ₗ[K] K ⊗[K] K := fun p q ↦
      if p = Multiplicative.ofAdd 1 ∧ q = Multiplicative.ofAdd 2 then 0
      else (TensorProduct.mk K K K).flip 1
    (∀ p (c : K), TensorProduct.rid K K (LinearMap.id.lTensor K
        (Δ p 1 (gradeCongr (K := K) (fun _ ↦ K) (mul_one p).symm c))) = c) ∧
      (∀ p (c : K), TensorProduct.lid K K (LinearMap.id.rTensor K
        (Δ 1 p (gradeCongr (K := K) (fun _ ↦ K) (one_mul p).symm c))) = c) ∧
      ¬ IsGroupCoalgebraComul (K := K) (π := Multiplicative (Fin 3)) (fun _ ↦ K) Δ := by
  intro Δ
  refine ⟨fun p c ↦ ?_, fun p c ↦ ?_, fun hco ↦ ?_⟩
  · have hq : (1 : Multiplicative (Fin 3)) ≠ Multiplicative.ofAdd 2 := by decide
    simp [Δ, hq]
  · have hp : (1 : Multiplicative (Fin 3)) ≠ Multiplicative.ofAdd 1 := by decide
    have htmul : c ⊗ₜ[K] (1 : K) = (1 : K) ⊗ₜ[K] c := by
      calc c ⊗ₜ[K] (1 : K) = (c • (1 : K)) ⊗ₜ[K] (1 : K) := by simp
        _ = (1 : K) ⊗ₜ[K] (c • (1 : K)) := TensorProduct.smul_tmul c (1 : K) (1 : K)
        _ = (1 : K) ⊗ₜ[K] c := by simp
    simp [Δ, hp, htmul]
  · have h1 := hco (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) (1 : K)
    rw [gradeCongr_const] at h1
    have hm11 : Multiplicative.ofAdd (1 : Fin 3) * Multiplicative.ofAdd 1 =
        Multiplicative.ofAdd 2 := by decide
    have hneq21 : ¬ (Multiplicative.ofAdd (2 : Fin 3) = Multiplicative.ofAdd 1 ∧
        Multiplicative.ofAdd (1 : Fin 3) = Multiplicative.ofAdd 2) := by decide
    have hneq11 : ¬ (Multiplicative.ofAdd (1 : Fin 3) = Multiplicative.ofAdd 1 ∧
        Multiplicative.ofAdd (1 : Fin 3) = Multiplicative.ofAdd 2) := by decide
    rw [hm11] at h1
    simp only [Δ, hneq21, ↓reduceIte, and_self, LinearMap.zero_apply, map_zero,
      LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul] at h1
    have h10 : (1 : K) = 0 := by
      simpa [hneq11] using congrArg (TensorProduct.rid K K)
        (congrArg ((TensorProduct.rid K K).toLinearMap.lTensor K) h1)
    exact one_ne_zero h10

/-- Over any nontrivial commutative ring $K$ and monoid $\pi$, the zero group-coalgebra on
`fun _ ↦ K` admits no counit. -/
theorem not_exists_isCounitalGroupCoalgebra_zero (K π : Type*) [CommRing K] [Nontrivial K]
    [Monoid π] :
    ¬ ∃ ε : K →ₗ[K] K, IsCounitalGroupCoalgebra (K := K) (π := π) (fun _ ↦ K)
      (0 : ∀ _ _ : π, K →ₗ[K] K ⊗[K] K) ε := by
  rintro ⟨ε, hε⟩; have h1 := hε.2.1 1 (1 : K); simp at h1

end ConstUniqueAndSectors

section RotaBaxterCooperators

variable {K C : Type*} [CommRing K] [AddCommGroup C] [Module K C]

/-- Single-module Rota–Baxter cooperator predicate of scalar weight $\gamma \in K$ on
$(C, \Delta)$. -/
def IsRotaBaxterCooperator (γ : K) (Δ : C →ₗ[K] C ⊗[K] C) (Q : C →ₗ[K] C) : Prop :=
  ∀ c : C, TensorProduct.map Q Q (Δ c) =
    Q.rTensor C (Δ (Q c)) + Q.lTensor C (Δ (Q c)) + γ • Δ (Q c)

/-- Definitional unfolding of `PaperLib.HopfGroup.IsRotaBaxterCooperator`. -/
theorem isRotaBaxterCooperator_def (γ : K) (Δ : C →ₗ[K] C ⊗[K] C) (Q : C →ₗ[K] C) :
    IsRotaBaxterCooperator γ Δ Q = (∀ c : C, TensorProduct.map Q Q (Δ c) =
      Q.rTensor C (Δ (Q c)) + Q.lTensor C (Δ (Q c)) + γ • Δ (Q c)) := by rfl

/-- Equational characterization of `PaperLib.HopfGroup.IsRotaBaxterCooperator`. -/
@[grind =] theorem isRotaBaxterCooperator_iff (γ : K) (Δ : C →ₗ[K] C ⊗[K] C)
    (Q : C →ₗ[K] C) :
    IsRotaBaxterCooperator γ Δ Q ↔ ∀ c : C, TensorProduct.map Q Q (Δ c) =
      Q.rTensor C (Δ (Q c)) + Q.lTensor C (Δ (Q c)) + γ • Δ (Q c) := Iff.rfl

/-- Linear-map composition characterization of `PaperLib.HopfGroup.IsRotaBaxterCooperator`. -/
theorem isRotaBaxterCooperator_iff_comp (γ : K) (Δ : C →ₗ[K] C ⊗[K] C) (Q : C →ₗ[K] C) :
    IsRotaBaxterCooperator γ Δ Q ↔
      TensorProduct.map Q Q ∘ₗ Δ =
        (Q.rTensor C + Q.lTensor C + γ • LinearMap.id) ∘ₗ Δ ∘ₗ Q := by
  rw [isRotaBaxterCooperator_iff]
  exact ⟨fun h ↦ LinearMap.ext fun c ↦ by simpa [LinearMap.add_apply] using h c,
    fun h c ↦ by simpa [LinearMap.add_apply] using LinearMap.congr_fun h c⟩

/-- The zero endomorphism $0 : C \to_K C$ is a Rota–Baxter cooperator of any weight $\gamma$. -/
theorem isRotaBaxterCooperator_zero (γ : K) (Δ : C →ₗ[K] C ⊗[K] C) :
    IsRotaBaxterCooperator γ Δ (0 : C →ₗ[K] C) := fun _ ↦ by simp

/-- Scalar-identity criterion: $r \cdot \mathrm{id}_C$ is a Rota–Baxter cooperator of weight
$\gamma$ on $(C, \Delta)$ if and only if $(r (r + \gamma)) \cdot \Delta = 0$. -/
theorem isRotaBaxterCooperator_smul_id_iff (γ r : K) (Δ : C →ₗ[K] C ⊗[K] C) :
    IsRotaBaxterCooperator γ Δ (r • LinearMap.id) ↔ (r * (r + γ)) • Δ = 0 := by
  have hmap : TensorProduct.map (r • LinearMap.id (R := K) (M := C))
      (r • LinearMap.id (R := K) (M := C)) = (r * r) • LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_smul]
  have hr : (r • LinearMap.id (R := K) (M := C)).rTensor C = r • LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by simp [TensorProduct.smul_tmul']
  have hl : (r • LinearMap.id (R := K) (M := C)).lTensor C = r • LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [isRotaBaxterCooperator_iff_comp, hmap, hr, hl, LinearMap.ext_iff, LinearMap.ext_iff]
  refine forall_congr' fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, ← add_smul,
    ← mul_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub := sub_eq_zero.mpr h.symm
    rw [← sub_smul] at hsub
    convert hsub using 2; ring
  · have h0 : (r * (r + γ)) • Δ c = 0 := h
    have heq : r * (r + r + γ) = r * r + r * (r + γ) := by ring
    rw [heq, add_smul, h0, add_zero]

/-- For every $\gamma \in K$, $-\gamma \cdot \mathrm{id}_C$ is a Rota–Baxter cooperator of weight
$\gamma$ on $(C, \Delta)$. -/
theorem isRotaBaxterCooperator_neg_smul_id (γ : K) (Δ : C →ₗ[K] C ⊗[K] C) :
    IsRotaBaxterCooperator γ Δ (-γ • LinearMap.id) := by
  rw [isRotaBaxterCooperator_smul_id_iff]; simp

/-- Scalar rescaling: if $Q$ is a Rota–Baxter cooperator of weight $\gamma$ on $(C, \Delta)$ and
$r \in K$, then $r \cdot Q$ is a Rota–Baxter cooperator of weight $r \gamma$ on $(C, \Delta)$. -/
theorem IsRotaBaxterCooperator.smul {γ : K} {Δ : C →ₗ[K] C ⊗[K] C} {Q : C →ₗ[K] C}
    (hQ : IsRotaBaxterCooperator γ Δ Q) (r : K) :
    IsRotaBaxterCooperator (r * γ) Δ (r • Q) := by
  intro c
  have hmap : TensorProduct.map (r • Q) (r • Q) = (r * r) • TensorProduct.map Q Q :=
    TensorProduct.ext' fun x y ↦ by
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_smul]
  have hr : (r • Q).rTensor C = r • Q.rTensor C :=
    TensorProduct.ext' fun x y ↦ by simp [TensorProduct.smul_tmul']
  have hl : (r • Q).lTensor C = r • Q.lTensor C := TensorProduct.ext' fun x y ↦ by simp
  rw [LinearMap.congr_fun hmap (Δ c), LinearMap.smul_apply, hQ c, smul_add, smul_add, hr, hl]
  simp only [LinearMap.smul_apply, map_smul, ← mul_smul]
  congr 1; ring_nf

/-- Conjugate (or dual) cooperator $\widetilde{Q} = -\gamma\,\mathrm{id}_C - Q$ of weight
$\gamma \in K$. -/
def cooperatorDual (γ : K) (Q : C →ₗ[K] C) : C →ₗ[K] C := -γ • LinearMap.id - Q

/-- Definitional unfolding of `PaperLib.HopfGroup.cooperatorDual`. -/
theorem cooperatorDual_def (γ : K) (Q : C →ₗ[K] C) :
    cooperatorDual γ Q = -γ • LinearMap.id - Q := by rfl

@[simp, grind =] theorem cooperatorDual_apply (γ : K) (Q : C →ₗ[K] C) (c : C) :
    cooperatorDual γ Q c = -γ • c - Q c := by rfl

/-- Applying `PaperLib.HopfGroup.cooperatorDual γ` twice recovers $Q$. -/
@[simp, grind =] theorem cooperatorDual_cooperatorDual (γ : K) (Q : C →ₗ[K] C) :
    cooperatorDual γ (cooperatorDual γ Q) = Q :=
  LinearMap.ext fun c ↦ sub_sub_cancel (-γ • c) (Q c)

/-- Involutive duality: if $Q$ is a Rota–Baxter cooperator of weight $\gamma$ on $(C, \Delta)$,
then `cooperatorDual γ Q` is also a Rota–Baxter cooperator of weight $\gamma$ on $(C, \Delta)$. -/
theorem IsRotaBaxterCooperator.dual {γ : K} {Δ : C →ₗ[K] C ⊗[K] C} {Q : C →ₗ[K] C}
    (hQ : IsRotaBaxterCooperator γ Δ Q) :
    IsRotaBaxterCooperator γ Δ (cooperatorDual γ Q) := by
  intro c
  have hmap : TensorProduct.map (cooperatorDual γ Q) (cooperatorDual γ Q) =
      (γ * γ) • LinearMap.id + γ • Q.rTensor C + γ • Q.lTensor C + TensorProduct.map Q Q :=
    TensorProduct.ext' fun x y ↦ by
      simp only [cooperatorDual_apply, sub_eq_add_neg, neg_smul, TensorProduct.map_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add,
        smul_neg, mul_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      abel
  have hsum : (cooperatorDual γ Q).rTensor C + (cooperatorDual γ Q).lTensor C +
        γ • LinearMap.id = -(γ • LinearMap.id + Q.rTensor C + Q.lTensor C) :=
    TensorProduct.ext' fun x y ↦ by
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, cooperatorDual_apply,
        neg_smul, sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul]
      abel
  have hc : Δ (cooperatorDual γ Q c) = -(γ • Δ c + Δ (Q c)) := by
    rw [cooperatorDual_apply, neg_smul, map_sub, map_neg, map_smul, sub_eq_add_neg, neg_add]
  let S : C ⊗[K] C →ₗ[K] C ⊗[K] C :=
    (cooperatorDual γ Q).rTensor C + (cooperatorDual γ Q).lTensor C + γ • LinearMap.id
  have hrhs : (cooperatorDual γ Q).rTensor C (Δ (cooperatorDual γ Q c)) +
      (cooperatorDual γ Q).lTensor C (Δ (cooperatorDual γ Q c)) + γ • Δ (cooperatorDual γ Q c) =
      S (Δ (cooperatorDual γ Q c)) := by rfl
  rw [LinearMap.congr_fun hmap (Δ c), hrhs, show S = _ from hsum, hc, LinearMap.neg_apply,
    map_neg, neg_neg]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
    smul_add, mul_smul, hQ c]
  abel

/-- `cooperatorDual γ Q` is a Rota–Baxter cooperator of weight $\gamma$ iff $Q$ is. -/
@[grind =] theorem isRotaBaxterCooperator_cooperatorDual_iff (γ : K)
    (Δ : C →ₗ[K] C ⊗[K] C) (Q : C →ₗ[K] C) :
    IsRotaBaxterCooperator γ Δ (cooperatorDual γ Q) ↔ IsRotaBaxterCooperator γ Δ Q :=
  ⟨fun h ↦ cooperatorDual_cooperatorDual γ Q ▸ h.dual, IsRotaBaxterCooperator.dual⟩

end RotaBaxterCooperators

/-- Negative witness: over any nontrivial commutative ring $K$ with $\Delta(r) = r \otimes 1$,
`LinearMap.id` fails `IsRotaBaxterCooperator 0 Δ id`. -/
theorem not_isRotaBaxterCooperator_zero_id (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ IsRotaBaxterCooperator (0 : K) ((TensorProduct.mk K K K).flip 1) LinearMap.id := by
  intro h
  have h1 : LinearMap.id (R := K) (M := K) = (1 : K) • LinearMap.id := (one_smul K _).symm
  rw [h1, isRotaBaxterCooperator_smul_id_iff] at h
  have h10 : (1 : K) = 0 := by
    simpa using congrArg (TensorProduct.rid K K) (LinearMap.congr_fun h (1 : K))
  exact one_ne_zero h10

/-- Concrete $\mathbb{Z}$-valued negative witness: `LinearMap.id` on $\mathbb{Z}$ with
$\Delta(n) = n \otimes 1$ is not a weight-$0$ Rota–Baxter cooperator. -/
theorem not_isRotaBaxterCooperator_zero_id_int :
    ¬ IsRotaBaxterCooperator (0 : ℤ) ((TensorProduct.mk ℤ ℤ ℤ).flip 1) LinearMap.id :=
  not_isRotaBaxterCooperator_zero_id ℤ

section AlgebraGradeTransport

/-- Grade transport along `h : φ = ψ` preserves `1` in a graded ring family. -/
@[simp, grind =] theorem gradeCongr_one {K π : Type*} [CommRing K] (C : π → Type*)
    [∀ φ, Ring (C φ)] [∀ φ, Module K (C φ)] {φ ψ : π} (h : φ = ψ) :
    gradeCongr (K := K) C h (1 : C φ) = 1 := by subst h; simp

/-- Grade transport along `h : φ = ψ` preserves multiplication in a graded ring family. -/
@[simp, grind =] theorem gradeCongr_mul {K π : Type*} [CommRing K] (C : π → Type*)
    [∀ φ, NonUnitalRing (C φ)] [∀ φ, Module K (C φ)] {φ ψ : π} (h : φ = ψ) (x y : C φ) :
    gradeCongr (K := K) C h (x * y) =
      gradeCongr (K := K) C h x * gradeCongr (K := K) C h y := by subst h; simp

/-- Grade transport along `h : φ = ψ` commutes with `algebraMap K (C _)`. -/
@[simp, grind =] theorem gradeCongr_algebraMap {K π : Type*} [CommRing K] (C : π → Type*)
    [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)] {φ ψ : π} (h : φ = ψ) (r : K) :
    gradeCongr (K := K) C h (algebraMap K (C φ) r) = algebraMap K (C ψ) r := by subst h; simp

/-- Canonical $K$-algebra equivalence $C_\varphi \simeq_{\mathrm{alg}} C_\psi$ induced by
`h : φ = ψ`. -/
def gradeCongrAlgEquiv {K π : Type*} [CommRing K] (C : π → Type*)
    [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)] {φ ψ : π} (h : φ = ψ) : C φ ≃ₐ[K] C ψ :=
  AlgEquiv.ofLinearEquiv (gradeCongr (K := K) C h) (gradeCongr_one C h) (gradeCongr_mul C h)

@[simp, grind =] theorem gradeCongrAlgEquiv_apply {K π : Type*} [CommRing K] (C : π → Type*)
    [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)] {φ ψ : π} (h : φ = ψ) (x : C φ) :
    gradeCongrAlgEquiv (K := K) C h x = gradeCongr (K := K) C h x := by rfl

end AlgebraGradeTransport

section ComulAlgCompat

variable {K M₁ M₂ M₃ : Type*} [CommRing K]
  [NonUnitalRing M₁] [Module K M₁] [IsScalarTower K M₁ M₁] [SMulCommClass K M₁ M₁]
  [NonUnitalRing M₂] [Module K M₂] [IsScalarTower K M₂ M₂] [SMulCommClass K M₂ M₂]
  [NonUnitalRing M₃] [Module K M₃]

/-- Multiplicativity predicate for $\Delta : M_3 \to_K M_1 \otimes_K M_2$ between (possibly
nonunital) $K$-algebras: $\Delta(a b) = \Delta(a) \Delta(b)$ in $M_1 \otimes_K M_2$. -/
def IsComulAlgCompat (Δ : M₃ →ₗ[K] M₁ ⊗[K] M₂) : Prop := ∀ a b : M₃, Δ (a * b) = Δ a * Δ b

/-- Definitional unfolding of `PaperLib.HopfGroup.IsComulAlgCompat`. -/
theorem isComulAlgCompat_def (Δ : M₃ →ₗ[K] M₁ ⊗[K] M₂) :
    IsComulAlgCompat Δ = (∀ a b : M₃, Δ (a * b) = Δ a * Δ b) := by rfl

/-- Equational characterization of `PaperLib.HopfGroup.IsComulAlgCompat`. -/
@[grind =] theorem isComulAlgCompat_iff (Δ : M₃ →ₗ[K] M₁ ⊗[K] M₂) :
    IsComulAlgCompat Δ ↔ ∀ a b : M₃, Δ (a * b) = Δ a * Δ b := Iff.rfl

/-- The zero map $0 : M_3 \to_K M_1 \otimes_K M_2$ satisfies `PaperLib.HopfGroup.IsComulAlgCompat`.
-/
theorem isComulAlgCompat_zero : IsComulAlgCompat (0 : M₃ →ₗ[K] M₁ ⊗[K] M₂) := fun _ _ ↦ by simp

/-- Explicit tensor-swap characterization of `PaperLib.HopfGroup.IsComulAlgCompat` via
`TensorProduct.tensorTensorTensorComm`. -/
theorem isComulAlgCompat_iff_tensorTensorTensorComm (Δ : M₃ →ₗ[K] M₁ ⊗[K] M₂) :
    IsComulAlgCompat Δ ↔ ∀ a b : M₃,
      Δ (a * b) = TensorProduct.map (TensorProduct.lift (LinearMap.mul K M₁))
        (TensorProduct.lift (LinearMap.mul K M₂))
        (TensorProduct.tensorTensorTensorComm K M₁ M₂ M₁ M₂ (Δ a ⊗ₜ[K] Δ b)) := by
  have hmul : LinearMap.mul K (M₁ ⊗[K] M₂) = TensorProduct.curry
      (TensorProduct.map (TensorProduct.lift (LinearMap.mul K M₁))
        (TensorProduct.lift (LinearMap.mul K M₂)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm K M₁ M₂ M₁ M₂).toLinearMap) :=
    TensorProduct.ext' fun x₁ y₁ ↦ TensorProduct.ext' fun x₂ y₂ ↦ by simp
  have hmul_apply : ∀ z₁ z₂ : M₁ ⊗[K] M₂, z₁ * z₂ =
      TensorProduct.map (TensorProduct.lift (LinearMap.mul K M₁))
        (TensorProduct.lift (LinearMap.mul K M₂))
        (TensorProduct.tensorTensorTensorComm K M₁ M₂ M₁ M₂ (z₁ ⊗ₜ[K] z₂)) :=
    fun z₁ z₂ ↦ LinearMap.congr_fun (LinearMap.congr_fun hmul z₁) z₂
  simp [isComulAlgCompat_iff, hmul_apply]

end ComulAlgCompat

/-- Any unital $K$-algebra homomorphism $f : M_3 \to_{\mathrm{alg}} M_1 \otimes_K M_2$ satisfies
`PaperLib.HopfGroup.IsComulAlgCompat`. -/
theorem isComulAlgCompat_of_algHom {K M₁ M₂ M₃ : Type*} [CommRing K]
    [Ring M₁] [Algebra K M₁] [Ring M₂] [Algebra K M₂] [Ring M₃] [Algebra K M₃]
    (f : M₃ →ₐ[K] M₁ ⊗[K] M₂) : IsComulAlgCompat f.toLinearMap := fun a b ↦ f.map_mul a b

section SemiAndHopfCoalgebra

/-- Semi-Hopf group-coalgebra over a semigroup $\pi$: unital $K$-algebras $\{C_\varphi\}$ equipped
with coassociative $K$-algebra homomorphisms $\Delta_{p,q} : C_{pq} \to_{\mathrm{alg}}
C_p \otimes_K C_q$. -/
@[ext]
structure SemiHopfGroupCoalgebra (K π : Type*) [CommRing K] [Semigroup π] (C : π → Type*)
    [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)] where
  /-- Graded comultiplication $K$-algebra homomorphisms
  $\Delta_{p,q} : C_{pq} \to_{\mathrm{alg}} C_p \otimes_K C_q$. -/
  comulAlgHom : ∀ p q : π, C (p * q) →ₐ[K] C p ⊗[K] C q
  /-- Graded coassociativity of `comulAlgHom`. -/
  coassoc' : IsGroupCoalgebraComul C fun p q ↦ (comulAlgHom p q).toLinearMap

namespace SemiHopfGroupCoalgebra

variable {K π : Type*} [CommRing K] [Semigroup π] {C : π → Type*}
  [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)]

/-- Forgetful projection from `PaperLib.HopfGroup.SemiHopfGroupCoalgebra` to
`PaperLib.HopfGroup.GroupCoalgebra`. -/
def toGroupCoalgebra (H : SemiHopfGroupCoalgebra K π C) : GroupCoalgebra K π C :=
  ⟨fun p q ↦ (H.comulAlgHom p q).toLinearMap, H.coassoc'⟩

@[simp, grind =] theorem toGroupCoalgebra_comul (H : SemiHopfGroupCoalgebra K π C) (p q : π) :
    H.toGroupCoalgebra.comul p q = (H.comulAlgHom p q).toLinearMap := by rfl

/-- Graded coassociativity for a `PaperLib.HopfGroup.SemiHopfGroupCoalgebra`. -/
theorem coassoc (H : SemiHopfGroupCoalgebra K π C) (p q t : π) (c : C ((p * q) * t)) :
    TensorProduct.assoc K (C p) (C q) (C t)
        ((H.comulAlgHom p q).toLinearMap.rTensor (C t) (H.comulAlgHom (p * q) t c)) =
      (H.comulAlgHom q t).toLinearMap.lTensor (C p)
        (H.comulAlgHom p (q * t) (gradeCongr (K := K) C (_root_.mul_assoc p q t) c)) :=
  H.coassoc' p q t c

/-- Multiplicativity witness `PaperLib.HopfGroup.IsComulAlgCompat` for each `comulAlgHom p q`. -/
theorem comul_mul (H : SemiHopfGroupCoalgebra K π C) (p q : π) :
    IsComulAlgCompat (H.comulAlgHom p q).toLinearMap :=
  isComulAlgCompat_of_algHom (H.comulAlgHom p q)

private lemma comulAlgHom_gradeCongr_left (H : SemiHopfGroupCoalgebra K π C) {p p' : π} (q : π)
    (hp : p = p') (c : C (p * q)) :
    (gradeCongr (K := K) C hp).toLinearMap.rTensor (C q) (H.comulAlgHom p q c) =
      H.comulAlgHom p' q (gradeCongr (K := K) C (congrArg (· * q) hp) c) := by subst hp; simp

private lemma comulAlgHom_gradeCongr_right (H : SemiHopfGroupCoalgebra K π C) (p : π) {q q' : π}
    (hq : q = q') (c : C (p * q)) :
    (gradeCongr (K := K) C hq).toLinearMap.lTensor (C p) (H.comulAlgHom p q c) =
      H.comulAlgHom p q' (gradeCongr (K := K) C (congrArg (p * ·) hq) c) := by subst hq; simp

end SemiHopfGroupCoalgebra

/-- Counital semi-Hopf group-coalgebra over a monoid $\pi$: a
`PaperLib.HopfGroup.SemiHopfGroupCoalgebra`
equipped with a counit $K$-algebra homomorphism $\varepsilon : C_1 \to_{\mathrm{alg}} K$. -/
@[ext]
structure CounitalSemiHopfGroupCoalgebra (K π : Type*) [CommRing K] [Monoid π] (C : π → Type*)
    [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)] extends SemiHopfGroupCoalgebra K π C where
  /-- Neutral-sector counit $K$-algebra homomorphism $\varepsilon : C_1 \to_{\mathrm{alg}} K$. -/
  counitAlgHom : C 1 →ₐ[K] K
  /-- Left counitality $(\varepsilon \otimes \mathrm{id}_{C_p})(\Delta_{1,p}(\theta_{p, 1 \cdot p}
  (c))) = 1 \otimes c$. -/
  rTensor_counit' : ∀ (p : π) (c : C p),
    counitAlgHom.toLinearMap.rTensor (C p)
      (comulAlgHom 1 p (gradeCongr (K := K) C (one_mul p).symm c)) = 1 ⊗ₜ[K] c
  /-- Right counitality $(\mathrm{id}_{C_p} \otimes \varepsilon)(\Delta_{p,1}(\theta_{p, p \cdot 1}
  (c))) = c \otimes 1$. -/
  lTensor_counit' : ∀ (p : π) (c : C p),
    counitAlgHom.toLinearMap.lTensor (C p)
      (comulAlgHom p 1 (gradeCongr (K := K) C (mul_one p).symm c)) = c ⊗ₜ[K] 1

namespace CounitalSemiHopfGroupCoalgebra

variable {K π : Type*} [CommRing K] [Monoid π] {C : π → Type*}
  [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)]

/-- Forgetful projection to `PaperLib.HopfGroup.CounitalGroupCoalgebra`. -/
def toCounitalGroupCoalgebra (H : CounitalSemiHopfGroupCoalgebra K π C) :
    CounitalGroupCoalgebra K π C where
  toGroupCoalgebra := H.toGroupCoalgebra
  counit := H.counitAlgHom.toLinearMap
  rTensor_counit' := H.rTensor_counit'
  lTensor_counit' := H.lTensor_counit'

@[simp, grind =] theorem toCounitalGroupCoalgebra_comul (H : CounitalSemiHopfGroupCoalgebra K π C)
    (p q : π) : H.toCounitalGroupCoalgebra.comul p q = (H.comulAlgHom p q).toLinearMap := by rfl

@[simp, grind =] theorem toCounitalGroupCoalgebra_counit
    (H : CounitalSemiHopfGroupCoalgebra K π C) :
    H.toCounitalGroupCoalgebra.counit = H.counitAlgHom.toLinearMap := by rfl

@[simp, grind =] theorem rTensor_counit_comulAlgHom (H : CounitalSemiHopfGroupCoalgebra K π C)
    (p : π) (c : C (1 * p)) :
    H.counitAlgHom.toLinearMap.rTensor (C p) (H.comulAlgHom 1 p c) =
      1 ⊗ₜ[K] gradeCongr (K := K) C (one_mul p) c :=
  H.toCounitalGroupCoalgebra.rTensor_counit_comul p c

@[simp, grind =] theorem lTensor_counit_comulAlgHom (H : CounitalSemiHopfGroupCoalgebra K π C)
    (p : π) (c : C (p * 1)) :
    H.counitAlgHom.toLinearMap.lTensor (C p) (H.comulAlgHom p 1 c) =
      gradeCongr (K := K) C (mul_one p) c ⊗ₜ[K] 1 :=
  H.toCounitalGroupCoalgebra.lTensor_counit_comul p c

/-- Induced $K$-bialgebra structure on the neutral sector $C_1$. -/
@[instance_reducible]
def neutralBialgebra (H : CounitalSemiHopfGroupCoalgebra K π C) : Bialgebra K (C 1) where
  toCoalgebra := H.toCounitalGroupCoalgebra.neutralCoalgebra
  counit_one := H.counitAlgHom.map_one
  mul_compr₂_counit := LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ H.counitAlgHom.map_mul a b
  comul_one := by
    change H.comulAlgHom 1 1 (gradeCongr (K := K) C (mul_one (1 : π)).symm 1) = 1
    rw [gradeCongr_one, map_one]
  mul_compr₂_comul := LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    change H.comulAlgHom 1 1 (gradeCongr (K := K) C (mul_one (1 : π)).symm (a * b)) =
      H.comulAlgHom 1 1 (gradeCongr (K := K) C (mul_one (1 : π)).symm a) *
        H.comulAlgHom 1 1 (gradeCongr (K := K) C (mul_one (1 : π)).symm b)
    rw [gradeCongr_mul, map_mul]

end CounitalSemiHopfGroupCoalgebra

/-- Virelizier–Turaev Hopf group-coalgebra over a commutative ring $K$ and a group $\pi$. -/
@[ext]
structure HopfGroupCoalgebra (K π : Type*) [CommRing K] [Group π] (C : π → Type*)
    [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)] extends CounitalSemiHopfGroupCoalgebra K π C where
  /-- Graded antipode map $S_\varphi : C_\varphi \to_K C_{\varphi^{-1}}$. -/
  antipode : ∀ φ : π, C φ →ₗ[K] C φ⁻¹
  /-- Left antipode identity in $C_\varphi$ via $S_{\varphi^{-1}}$ and
  $\Delta_{\varphi^{-1},\varphi}$. -/
  mul_antipode_left' : ∀ (φ : π) (c : C 1),
    LinearMap.mul' K (C φ)
      (((gradeCongr (K := K) C (inv_inv φ)).toLinearMap ∘ₗ antipode φ⁻¹).rTensor (C φ)
        (comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm c))) =
      algebraMap K (C φ) (counitAlgHom c)
  /-- Right antipode identity in $C_\varphi$ via $S_{\varphi^{-1}}$ and
  $\Delta_{\varphi,\varphi^{-1}}$. -/
  mul_antipode_right' : ∀ (φ : π) (c : C 1),
    LinearMap.mul' K (C φ)
      (((gradeCongr (K := K) C (inv_inv φ)).toLinearMap ∘ₗ antipode φ⁻¹).lTensor (C φ)
        (comulAlgHom φ φ⁻¹ (gradeCongr (K := K) C (mul_inv_cancel φ).symm c))) =
      algebraMap K (C φ) (counitAlgHom c)

namespace HopfGroupCoalgebra

variable {K π : Type*} [CommRing K] [Group π] {C : π → Type*}
  [∀ φ, Ring (C φ)] [∀ φ, Algebra K (C φ)]

private lemma antipode_gradeCongr (S : ∀ ψ : π, C ψ →ₗ[K] C ψ⁻¹) {p q : π} (h : p = q) :
    (gradeCongr (K := K) C (congrArg Inv.inv h)).toLinearMap ∘ₗ S p =
      S q ∘ₗ (gradeCongr (K := K) C h).toLinearMap := by subst h; ext; simp

/-- Left antipode identity in $C_\varphi$ for a `PaperLib.HopfGroup.HopfGroupCoalgebra`. -/
theorem mul_antipode_left (H : HopfGroupCoalgebra K π C) (φ : π) (c : C 1) :
    LinearMap.mul' K (C φ)
      (((gradeCongr (K := K) C (inv_inv φ)).toLinearMap ∘ₗ H.antipode φ⁻¹).rTensor (C φ)
        (H.comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm c))) =
      algebraMap K (C φ) (H.counitAlgHom c) := H.mul_antipode_left' φ c

/-- Right antipode identity in $C_\varphi$ for a `PaperLib.HopfGroup.HopfGroupCoalgebra`. -/
theorem mul_antipode_right (H : HopfGroupCoalgebra K π C) (φ : π) (c : C 1) :
    LinearMap.mul' K (C φ)
      (((gradeCongr (K := K) C (inv_inv φ)).toLinearMap ∘ₗ H.antipode φ⁻¹).lTensor (C φ)
        (H.comulAlgHom φ φ⁻¹ (gradeCongr (K := K) C (mul_inv_cancel φ).symm c))) =
      algebraMap K (C φ) (H.counitAlgHom c) := H.mul_antipode_right' φ c

/-- Left antipode identity specialized at $\varphi^{-1}$, landing directly in $C_{\varphi^{-1}}$. -/
theorem mul_antipode_rTensor_inv (H : HopfGroupCoalgebra K π C) (φ : π) (c : C 1) :
    LinearMap.mul' K (C φ⁻¹) ((H.antipode φ).rTensor (C φ⁻¹)
        (H.comulAlgHom φ φ⁻¹ (gradeCongr (K := K) C (mul_inv_cancel φ).symm c))) =
      algebraMap K (C φ⁻¹) (H.counitAlgHom c) := by
  have h := H.mul_antipode_left φ⁻¹ c
  have hS : (gradeCongr (K := K) C (inv_inv φ⁻¹)).toLinearMap ∘ₗ H.antipode φ⁻¹⁻¹ =
      H.antipode φ ∘ₗ (gradeCongr (K := K) C (inv_inv φ)).toLinearMap := by
    rw [Subsingleton.elim (inv_inv φ⁻¹) (congrArg Inv.inv (inv_inv φ))]
    exact antipode_gradeCongr H.antipode (inv_inv φ)
  rw [hS, LinearMap.rTensor_comp, LinearMap.comp_apply,
    H.comulAlgHom_gradeCongr_left φ⁻¹ (inv_inv φ), gradeCongr_trans] at h
  exact h

/-- Right antipode identity specialized at $\varphi^{-1}$, landing directly in
$C_{\varphi^{-1}}$. -/
theorem mul_antipode_lTensor_inv (H : HopfGroupCoalgebra K π C) (φ : π) (c : C 1) :
    LinearMap.mul' K (C φ⁻¹) ((H.antipode φ).lTensor (C φ⁻¹)
        (H.comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm c))) =
      algebraMap K (C φ⁻¹) (H.counitAlgHom c) := by
  have h := H.mul_antipode_right φ⁻¹ c
  have hS : (gradeCongr (K := K) C (inv_inv φ⁻¹)).toLinearMap ∘ₗ H.antipode φ⁻¹⁻¹ =
      H.antipode φ ∘ₗ (gradeCongr (K := K) C (inv_inv φ)).toLinearMap := by
    rw [Subsingleton.elim (inv_inv φ⁻¹) (congrArg Inv.inv (inv_inv φ))]
    exact antipode_gradeCongr H.antipode (inv_inv φ)
  rw [hS, LinearMap.lTensor_comp, LinearMap.comp_apply,
    H.comulAlgHom_gradeCongr_right φ⁻¹ (inv_inv φ), gradeCongr_trans] at h
  exact h

private lemma coassoc_inv_bridge (H : CounitalSemiHopfGroupCoalgebra K π C) (φ : π) (x : C φ) :
    TensorProduct.assoc K (C φ) (C φ⁻¹) (C φ)
        (((H.comulAlgHom φ φ⁻¹).toLinearMap ∘ₗ
          (gradeCongr (K := K) C (mul_inv_cancel φ).symm).toLinearMap).rTensor (C φ)
          (H.comulAlgHom 1 φ (gradeCongr (K := K) C (one_mul φ).symm x))) =
      ((H.comulAlgHom φ⁻¹ φ).toLinearMap ∘ₗ
        (gradeCongr (K := K) C (inv_mul_cancel φ).symm).toLinearMap).lTensor (C φ)
        (H.comulAlgHom φ 1 (gradeCongr (K := K) C (mul_one φ).symm x)) := by
  have h1 : (φ * φ⁻¹) * φ = φ := by rw [mul_inv_cancel, one_mul]
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply,
    H.comulAlgHom_gradeCongr_left φ (mul_inv_cancel φ).symm,
    H.comulAlgHom_gradeCongr_right φ (inv_mul_cancel φ).symm]
  simpa only [gradeCongr_trans] using H.coassoc φ φ⁻¹ φ (gradeCongr (K := K) C h1.symm x)

/-- Antipode rigidity: the antipode family of a `PaperLib.HopfGroup.HopfGroupCoalgebra` is uniquely
determined by its underlying `PaperLib.HopfGroup.CounitalSemiHopfGroupCoalgebra`. -/
theorem antipode_unique {H₁ H₂ : HopfGroupCoalgebra K π C}
    (h : H₁.toCounitalSemiHopfGroupCoalgebra = H₂.toCounitalSemiHopfGroupCoalgebra) :
    H₁.antipode = H₂.antipode := by
  ext φ x
  let H₀ := H₁.toCounitalSemiHopfGroupCoalgebra
  let m3 : C φ⁻¹ ⊗[K] (C φ⁻¹ ⊗[K] C φ⁻¹) →ₗ[K] C φ⁻¹ :=
    LinearMap.mul' K (C φ⁻¹) ∘ₗ (LinearMap.mul' K (C φ⁻¹)).lTensor (C φ⁻¹)
  let T : C φ ⊗[K] (C φ⁻¹ ⊗[K] C φ) →ₗ[K] C φ⁻¹ :=
    m3 ∘ₗ TensorProduct.map (H₂.antipode φ) (TensorProduct.map LinearMap.id (H₁.antipode φ))
  have hLmap : T ∘ₗ (TensorProduct.assoc K (C φ) (C φ⁻¹) (C φ)).toLinearMap ∘ₗ
        ((H₀.comulAlgHom φ φ⁻¹).toLinearMap ∘ₗ
          (gradeCongr (K := K) C (mul_inv_cancel φ).symm).toLinearMap).rTensor (C φ) =
      H₁.antipode φ ∘ₗ (TensorProduct.lid K (C φ)).toLinearMap ∘ₗ
        H₀.counitAlgHom.toLinearMap.rTensor (C φ) := by
    refine TensorProduct.ext' fun u y ↦ ?_
    have hmul : T ∘ₗ (TensorProduct.assoc K (C φ) (C φ⁻¹) (C φ)).toLinearMap ∘ₗ
          (TensorProduct.mk K (C φ ⊗[K] C φ⁻¹) (C φ)).flip y =
        (LinearMap.mul K (C φ⁻¹)).flip (H₁.antipode φ y) ∘ₗ LinearMap.mul' K (C φ⁻¹) ∘ₗ
          (H₂.antipode φ).rTensor (C φ⁻¹) :=
      TensorProduct.ext' fun a b ↦ by simp [T, m3, _root_.mul_assoc]
    have hstep := LinearMap.congr_fun hmul
      (H₀.comulAlgHom φ φ⁻¹ (gradeCongr (K := K) C (mul_inv_cancel φ).symm u))
    have hH₂ : LinearMap.mul' K (C φ⁻¹) ((H₂.antipode φ).rTensor (C φ⁻¹)
          (H₀.comulAlgHom φ φ⁻¹ (gradeCongr (K := K) C (mul_inv_cancel φ).symm u))) =
        algebraMap K (C φ⁻¹) (H₀.counitAlgHom u) := by
      simpa [H₀, h] using H₂.mul_antipode_rTensor_inv φ u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.mul_apply', hH₂, ← Algebra.smul_def, ← map_smul] at hstep
    simpa [LinearMap.comp_apply] using hstep
  have hRmap : T ∘ₗ ((H₀.comulAlgHom φ⁻¹ φ).toLinearMap ∘ₗ
        (gradeCongr (K := K) C (inv_mul_cancel φ).symm).toLinearMap).lTensor (C φ) =
      H₂.antipode φ ∘ₗ (TensorProduct.rid K (C φ)).toLinearMap ∘ₗ
        H₀.counitAlgHom.toLinearMap.lTensor (C φ) := by
    refine TensorProduct.ext' fun y u ↦ ?_
    have hmul : T ∘ₗ TensorProduct.mk K (C φ) (C φ⁻¹ ⊗[K] C φ) y =
        LinearMap.mul K (C φ⁻¹) (H₂.antipode φ y) ∘ₗ LinearMap.mul' K (C φ⁻¹) ∘ₗ
          (H₁.antipode φ).lTensor (C φ⁻¹) := TensorProduct.ext' fun a b ↦ by simp [T, m3]
    have hstep := LinearMap.congr_fun hmul
      (H₀.comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm u))
    have hH₁ : LinearMap.mul' K (C φ⁻¹) ((H₁.antipode φ).lTensor (C φ⁻¹)
        (H₀.comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm u))) =
      algebraMap K (C φ⁻¹) (H₀.counitAlgHom u) := H₁.mul_antipode_lTensor_inv φ u
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.mul_apply', hH₁,
      ← Algebra.commutes, ← Algebra.smul_def, ← map_smul] at hstep
    simpa [LinearMap.comp_apply] using hstep
  have hbridge := congrArg T (coassoc_inv_bridge H₀ φ x)
  have h1 := LinearMap.congr_fun hLmap
    (H₀.comulAlgHom 1 φ (gradeCongr (K := K) C (one_mul φ).symm x))
  have h2 := LinearMap.congr_fun hRmap
    (H₀.comulAlgHom φ 1 (gradeCongr (K := K) C (mul_one φ).symm x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    CounitalSemiHopfGroupCoalgebra.rTensor_counit_comulAlgHom,
    CounitalSemiHopfGroupCoalgebra.lTensor_counit_comulAlgHom, gradeCongr_trans, gradeCongr_self,
    TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul] at h1 h2
  exact h1.symm.trans (hbridge.trans h2)

/-- Every graded antipode component preserves `1`: $S_\varphi(1) = 1$. -/
@[simp, grind =] theorem antipode_one (H : HopfGroupCoalgebra K π C) (φ : π) :
    H.antipode φ 1 = 1 := by
  simpa [Algebra.TensorProduct.one_def] using H.mul_antipode_rTensor_inv φ 1

/-- Every graded antipode component intertwines `algebraMap K (C _)`. -/
@[simp, grind =] theorem antipode_algebraMap (H : HopfGroupCoalgebra K π C) (φ : π) (r : K) :
    H.antipode φ (algebraMap K (C φ) r) = algebraMap K (C φ⁻¹) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, ← Algebra.algebraMap_eq_smul_one]

/-- Every graded antipode component is anti-multiplicative:
$S_\varphi(x y) = S_\varphi(y) S_\varphi(x)$ for all $x, y \in C_\varphi$. -/
theorem antipode_mul (H : HopfGroupCoalgebra K π C) (φ : π) (x y : C φ) :
    H.antipode φ (x * y) = H.antipode φ y * H.antipode φ x := by
  let w1 : C φ →ₗ[K] C φ →ₗ[K] C φ⁻¹ := (LinearMap.mul K (C φ)).compr₂ (H.antipode φ)
  let w3 : C φ →ₗ[K] C φ →ₗ[K] C φ⁻¹ :=
    ((LinearMap.mul K (C φ⁻¹)).flip).compl₁₂ (H.antipode φ) (H.antipode φ)
  let w23 := (TensorProduct.map₂ (LinearMap.mul K (C φ⁻¹)) w3).compr₂ (LinearMap.mul' K (C φ⁻¹))
  let W := (TensorProduct.map₂ w1 w23).compr₂ (LinearMap.mul' K (C φ⁻¹))
  let fL : C 1 ⊗[K] C φ →ₗ[K] C φ ⊗[K] (C φ⁻¹ ⊗[K] C φ) :=
    (TensorProduct.assoc K (C φ) (C φ⁻¹) (C φ)).toLinearMap ∘ₗ
      ((H.comulAlgHom φ φ⁻¹).toLinearMap ∘ₗ
        (gradeCongr (K := K) C (mul_inv_cancel φ).symm).toLinearMap).rTensor (C φ)
  let fR : C φ ⊗[K] C 1 →ₗ[K] C φ ⊗[K] (C φ⁻¹ ⊗[K] C φ) :=
    ((H.comulAlgHom φ⁻¹ φ).toLinearMap ∘ₗ
      (gradeCongr (K := K) C (inv_mul_cancel φ).symm).toLinearMap).lTensor (C φ)
  let pL := (TensorProduct.lid K (C φ)).toLinearMap ∘ₗ H.counitAlgHom.toLinearMap.rTensor (C φ)
  let pR := (TensorProduct.rid K (C φ)).toLinearMap ∘ₗ H.counitAlgHom.toLinearMap.lTensor (C φ)
  have hWL : W.compl₁₂ fL fL = w3.compl₁₂ pL pL := by
    refine TensorProduct.ext' fun u c₁ ↦ TensorProduct.ext' fun v c₂ ↦ ?_
    let fc := fun c : C φ ↦ (TensorProduct.assoc K (C φ) (C φ⁻¹) (C φ)).toLinearMap ∘ₗ
      (TensorProduct.mk K (C φ ⊗[K] C φ⁻¹) (C φ)).flip c
    have h12 : W.compl₁₂ (fc c₁) (fc c₂) = (LinearMap.mul K (C φ ⊗[K] C φ⁻¹)).compr₂
        ((LinearMap.mul K (C φ⁻¹)).flip (H.antipode φ c₂ * H.antipode φ c₁) ∘ₗ
          LinearMap.mul' K (C φ⁻¹) ∘ₗ (H.antipode φ).rTensor (C φ⁻¹)) :=
      TensorProduct.ext' fun a₁ b₁ ↦ TensorProduct.ext' fun a₂ b₂ ↦ by
        simp [fc, W, w1, w23, w3, _root_.mul_assoc]
    have hstep := LinearMap.congr_fun (LinearMap.congr_fun h12
      (H.comulAlgHom φ φ⁻¹ (gradeCongr (K := K) C (mul_inv_cancel φ).symm u)))
      (H.comulAlgHom φ φ⁻¹ (gradeCongr (K := K) C (mul_inv_cancel φ).symm v))
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.mul_apply', ← map_mul, ← gradeCongr_mul,
      H.mul_antipode_rTensor_inv] at hstep
    calc W (fL (u ⊗ₜ[K] c₁)) (fL (v ⊗ₜ[K] c₂))
        = algebraMap K (C φ⁻¹) (H.counitAlgHom (u * v)) *
            (H.antipode φ c₂ * H.antipode φ c₁) := hstep
      _ = (H.counitAlgHom v • H.antipode φ c₂) * (H.counitAlgHom u • H.antipode φ c₁) := by
          rw [map_mul H.counitAlgHom, ← Algebra.smul_def, mul_comm (H.counitAlgHom u),
            ← smul_smul, ← mul_smul_comm, ← smul_mul_assoc]
      _ = (w3.compl₁₂ pL pL) (u ⊗ₜ[K] c₁) (v ⊗ₜ[K] c₂) := by
          simp [w3, pL, smul_comm (H.counitAlgHom u)]
  have hWR : W.compl₁₂ fR fR = w1.compl₁₂ pR pR := by
    refine TensorProduct.ext' fun a₁ u ↦ TensorProduct.ext' fun a₂ v ↦ ?_
    have h23v : w23.flip (H.comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm v)) =
        H.counitAlgHom v • (LinearMap.mul' K (C φ⁻¹) ∘ₗ (H.antipode φ).lTensor (C φ⁻¹)) := by
      refine TensorProduct.ext' fun b₁ c₁ ↦ ?_
      have hbc : w23 (b₁ ⊗ₜ[K] c₁) = (LinearMap.mul K (C φ⁻¹)).flip (H.antipode φ c₁) ∘ₗ
          LinearMap.mul K (C φ⁻¹) b₁ ∘ₗ LinearMap.mul' K (C φ⁻¹) ∘ₗ
            (H.antipode φ).lTensor (C φ⁻¹) :=
        TensorProduct.ext' fun b₂ c₂ ↦ by simp [w23, w3, _root_.mul_assoc]
      have hv := LinearMap.congr_fun hbc
        (H.comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm v))
      simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mul_apply',
        H.mul_antipode_lTensor_inv, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc] at hv ⊢
      exact hv
    have huv := LinearMap.congr_fun h23v
      (H.comulAlgHom φ⁻¹ φ (gradeCongr (K := K) C (inv_mul_cancel φ).symm u))
    simp only [LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      H.mul_antipode_lTensor_inv] at huv
    calc W (fR (a₁ ⊗ₜ[K] u)) (fR (a₂ ⊗ₜ[K] v))
        = H.antipode φ (a₁ * a₂) *
            (H.counitAlgHom v • algebraMap K (C φ⁻¹) (H.counitAlgHom u)) := by
          simp [W, fR, w1, huv]
      _ = H.antipode φ ((H.counitAlgHom u • a₁) * (H.counitAlgHom v • a₂)) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_smul_comm, mul_one,
            mul_comm (H.counitAlgHom v), ← map_smul, ← smul_mul_smul_comm]
      _ = (w1.compl₁₂ pR pR) (a₁ ⊗ₜ[K] u) (a₂ ⊗ₜ[K] v) := by simp [w1, pR]
  have heq := congrArg₂ (fun p q ↦ W p q)
    (coassoc_inv_bridge H.toCounitalSemiHopfGroupCoalgebra φ x)
    (coassoc_inv_bridge H.toCounitalSemiHopfGroupCoalgebra φ y)
  have h1 := LinearMap.congr_fun
    (LinearMap.congr_fun hWL (H.comulAlgHom 1 φ (gradeCongr (K := K) C (one_mul φ).symm x)))
    (H.comulAlgHom 1 φ (gradeCongr (K := K) C (one_mul φ).symm y))
  have h2 := LinearMap.congr_fun
    (LinearMap.congr_fun hWR (H.comulAlgHom φ 1 (gradeCongr (K := K) C (mul_one φ).symm x)))
    (H.comulAlgHom φ 1 (gradeCongr (K := K) C (mul_one φ).symm y))
  simp only [LinearMap.compl₁₂_apply, pL, pR, w1, w3, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
    CounitalSemiHopfGroupCoalgebra.rTensor_counit_comulAlgHom,
    CounitalSemiHopfGroupCoalgebra.lTensor_counit_comulAlgHom, gradeCongr_trans, gradeCongr_self,
    TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul] at h1 h2
  exact h2.symm.trans (heq.symm.trans h1)

/-- Induced ordinary $K$-Hopf algebra structure on the neutral sector $C_1$. -/
@[instance_reducible]
def neutralHopfAlgebra (H : HopfGroupCoalgebra K π C) : HopfAlgebra K (C 1) :=
  let hS : (gradeCongr (K := K) C inv_one).toLinearMap ∘ₗ H.antipode 1 =
      ((gradeCongr (K := K) C (inv_inv (1 : π))).toLinearMap ∘ₗ H.antipode 1⁻¹) ∘ₗ
        (gradeCongr (K := K) C inv_one.symm).toLinearMap := by
    rw [LinearMap.comp_assoc, ← antipode_gradeCongr H.antipode inv_one.symm, ← LinearMap.comp_assoc]
    congr 1; ext x; simp
  { toBialgebra := H.neutralBialgebra
    antipode := (gradeCongr (K := K) C inv_one).toLinearMap ∘ₗ H.antipode 1
    mul_antipode_rTensor_comul := LinearMap.ext fun c ↦ by
      change LinearMap.mul' K (C 1) (((gradeCongr (K := K) C inv_one).toLinearMap ∘ₗ
            H.antipode 1).rTensor (C 1)
          (H.comulAlgHom 1 1 (gradeCongr (K := K) C (mul_one (1 : π)).symm c))) =
        algebraMap K (C 1) (H.counitAlgHom c)
      rw [hS, LinearMap.rTensor_comp, LinearMap.comp_apply,
        H.comulAlgHom_gradeCongr_left 1 inv_one.symm, gradeCongr_trans]
      exact H.mul_antipode_left 1 c
    mul_antipode_lTensor_comul := LinearMap.ext fun c ↦ by
      change LinearMap.mul' K (C 1) (((gradeCongr (K := K) C inv_one).toLinearMap ∘ₗ
            H.antipode 1).lTensor (C 1)
          (H.comulAlgHom 1 1 (gradeCongr (K := K) C (mul_one (1 : π)).symm c))) =
        algebraMap K (C 1) (H.counitAlgHom c)
      rw [hS, LinearMap.lTensor_comp, LinearMap.comp_apply,
        H.comulAlgHom_gradeCongr_right 1 inv_one.symm, gradeCongr_trans]
      exact H.mul_antipode_right 1 c }

/-- Underlying antipode of `PaperLib.HopfGroup.HopfGroupCoalgebra.neutralHopfAlgebra`. -/
theorem neutralHopfAlgebra_antipode_apply (H : HopfGroupCoalgebra K π C) (c : C 1) :
    @HopfAlgebra.antipode K (C 1) _ _ H.neutralHopfAlgebra.toHopfAlgebraStruct c =
      gradeCongr (K := K) C inv_one (H.antipode 1 c) := by rfl

/-- Counit invariance on the neutral sector:
$\varepsilon(\theta_{1^{-1},1}(S_1(c))) = \varepsilon(c)$. -/
@[simp, grind =] theorem counit_antipode_one (H : HopfGroupCoalgebra K π C) (c : C 1) :
    H.counitAlgHom (gradeCongr (K := K) C inv_one (H.antipode 1 c)) = H.counitAlgHom c :=
  @HopfAlgebra.counit_antipode K (C 1) _ _ H.neutralHopfAlgebra c

end HopfGroupCoalgebra

/-- Constant `PaperLib.HopfGroup.SemiHopfGroupCoalgebra` on `fun _ ↦ B` induced by a $K$-bialgebra
$B$. -/
noncomputable def constSemiHopfGroupCoalgebra (K π B : Type*) [CommRing K] [Semigroup π]
    [Ring B] [Bialgebra K B] : SemiHopfGroupCoalgebra K π (fun _ ↦ B) where
  comulAlgHom _ _ := Bialgebra.comulAlgHom K B
  coassoc' _ _ _ _ := by simp

@[simp, grind =] theorem constSemiHopfGroupCoalgebra_comulAlgHom (K π B : Type*) [CommRing K]
    [Semigroup π] [Ring B] [Bialgebra K B] (p q : π) :
    (constSemiHopfGroupCoalgebra K π B).comulAlgHom p q = Bialgebra.comulAlgHom K B := by rfl

/-- Constant `PaperLib.HopfGroup.CounitalSemiHopfGroupCoalgebra` on `fun _ ↦ B` induced by a
$K$-bialgebra
$B$. -/
noncomputable def constCounitalSemiHopfGroupCoalgebra (K π B : Type*) [CommRing K] [Monoid π]
    [Ring B] [Bialgebra K B] : CounitalSemiHopfGroupCoalgebra K π (fun _ ↦ B) where
  toSemiHopfGroupCoalgebra := constSemiHopfGroupCoalgebra K π B
  counitAlgHom := Bialgebra.counitAlgHom K B
  rTensor_counit' _ _ := by simp
  lTensor_counit' _ _ := by simp

@[simp, grind =] theorem constCounitalSemiHopfGroupCoalgebra_comulAlgHom (K π B : Type*)
    [CommRing K] [Monoid π] [Ring B] [Bialgebra K B] (p q : π) :
    (constCounitalSemiHopfGroupCoalgebra K π B).comulAlgHom p q = Bialgebra.comulAlgHom K B := by
  rfl

@[simp, grind =] theorem constCounitalSemiHopfGroupCoalgebra_counitAlgHom (K π B : Type*)
    [CommRing K] [Monoid π] [Ring B] [Bialgebra K B] :
    (constCounitalSemiHopfGroupCoalgebra K π B).counitAlgHom = Bialgebra.counitAlgHom K B := by rfl

/-- Constant Virelizier–Turaev `PaperLib.HopfGroup.HopfGroupCoalgebra` on `fun _ ↦ H` induced by any
ordinary $K$-Hopf algebra $H$. -/
noncomputable def constHopfGroupCoalgebra (K π H : Type*) [CommRing K] [Group π]
    [Ring H] [HopfAlgebra K H] : HopfGroupCoalgebra K π (fun _ ↦ H) where
  toCounitalSemiHopfGroupCoalgebra := constCounitalSemiHopfGroupCoalgebra K π H
  antipode _ := HopfAlgebra.antipode K
  mul_antipode_left' φ _ := by
    have hg : (gradeCongr (K := K) (fun _ : π ↦ H) (inv_inv φ)).toLinearMap = LinearMap.id :=
      LinearMap.ext fun x : H ↦ gradeCongr_const (inv_inv φ) x
    simp [constCounitalSemiHopfGroupCoalgebra, constSemiHopfGroupCoalgebra, hg]
  mul_antipode_right' φ _ := by
    have hg : (gradeCongr (K := K) (fun _ : π ↦ H) (inv_inv φ)).toLinearMap = LinearMap.id :=
      LinearMap.ext fun x : H ↦ gradeCongr_const (inv_inv φ) x
    simp [constCounitalSemiHopfGroupCoalgebra, constSemiHopfGroupCoalgebra, hg]

section ConstHopfCoalgAPI

variable (K π H : Type*) [CommRing K] [Group π] [Ring H] [HopfAlgebra K H]

@[simp, grind =] theorem constHopfGroupCoalgebra_comulAlgHom (p q : π) :
    (constHopfGroupCoalgebra K π H).comulAlgHom p q = Bialgebra.comulAlgHom K H := by rfl

@[simp, grind =] theorem constHopfGroupCoalgebra_counitAlgHom :
    (constHopfGroupCoalgebra K π H).counitAlgHom = Bialgebra.counitAlgHom K H := by rfl

@[simp, grind =] theorem constHopfGroupCoalgebra_antipode (φ : π) :
    (constHopfGroupCoalgebra K π H).antipode φ = HopfAlgebra.antipode K := by rfl

end ConstHopfCoalgAPI

end SemiAndHopfCoalgebra

section Witnesses

/-- Non-commutativity witness on `constHopfGroupCoalgebra K π (HopfAlgebra.SweedlerFour K)`. -/
theorem constHopfGroupCoalgebra_sweedlerFour_noncomm (K π : Type*) [CommRing K] [Group π]
    (h2 : (2 : K) ≠ 0) :
    (HopfAlgebra.SweedlerFour.g : HopfAlgebra.SweedlerFour K) * HopfAlgebra.SweedlerFour.x ≠
      HopfAlgebra.SweedlerFour.x * HopfAlgebra.SweedlerFour.g := by
  simpa using constHopfGroupAlgebra_sweedlerFour_noncomm K π h2 1 1

/-- Non-cocommutativity witness on `constHopfGroupCoalgebra K π (HopfAlgebra.SweedlerFour K)`. -/
theorem constHopfGroupCoalgebra_sweedlerFour_noncocomm (K π : Type*) [CommRing K] [Nontrivial K]
    [Group π] (p q : π) :
    TensorProduct.comm K (HopfAlgebra.SweedlerFour K) (HopfAlgebra.SweedlerFour K)
        ((constHopfGroupCoalgebra K π (HopfAlgebra.SweedlerFour K)).comulAlgHom p q
          HopfAlgebra.SweedlerFour.x) ≠
      (constHopfGroupCoalgebra K π (HopfAlgebra.SweedlerFour K)).comulAlgHom q p
        HopfAlgebra.SweedlerFour.x := by
  simpa using HopfAlgebra.SweedlerFour.comm_comul_x_ne_comul_x (R := K)

/-- Antipode order witness $S_{\varphi^{-1}} \circ S_\varphi \neq \mathrm{id}$ on
`constHopfGroupCoalgebra K π (HopfAlgebra.SweedlerFour K)`. -/
theorem constHopfGroupCoalgebra_sweedlerFour_antipode_sq_ne_id (K π : Type*) [CommRing K]
    [Group π] (h2 : (2 : K) ≠ 0) (φ : π) :
    ((constHopfGroupCoalgebra K π (HopfAlgebra.SweedlerFour K)).antipode φ⁻¹).comp
        ((constHopfGroupCoalgebra K π (HopfAlgebra.SweedlerFour K)).antipode φ) ≠
      LinearMap.id := by
  simpa using HopfAlgebra.SweedlerFour.antipode_comp_antipode_ne_id (R := K) h2

/-- Concrete $\mathbb{Z}$-valued non-commutative, non-cocommutative Virelizier–Turaev Hopf
group-coalgebra witness over `Multiplicative ℤ` on `HopfAlgebra.SweedlerFour ℤ`. -/
theorem exists_nontrivial_noncomm_noncocomm_hopfGroupCoalgebra :
    let H := constHopfGroupCoalgebra ℤ (Multiplicative ℤ) (HopfAlgebra.SweedlerFour ℤ)
    (HopfAlgebra.SweedlerFour.g : HopfAlgebra.SweedlerFour ℤ) * HopfAlgebra.SweedlerFour.x ≠
      HopfAlgebra.SweedlerFour.x * HopfAlgebra.SweedlerFour.g ∧
      TensorProduct.comm ℤ (HopfAlgebra.SweedlerFour ℤ) (HopfAlgebra.SweedlerFour ℤ)
          (H.comulAlgHom (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
            HopfAlgebra.SweedlerFour.x) ≠
        H.comulAlgHom (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
          HopfAlgebra.SweedlerFour.x :=
  ⟨constHopfGroupCoalgebra_sweedlerFour_noncomm ℤ (Multiplicative ℤ) (by decide),
    constHopfGroupCoalgebra_sweedlerFour_noncocomm ℤ (Multiplicative ℤ) _ _⟩

/-- Non-scalar Rota–Baxter cooperator on `HopfAlgebra.SweedlerFour K` sending `1, g ↦ 0`,
`x ↦ -γ • x`, and `gx ↦ -γ • gx`. -/
def sweedlerCooperator {K : Type*} [CommRing K] (γ : K) :
    HopfAlgebra.SweedlerFour K →ₗ[K] HopfAlgebra.SweedlerFour K :=
  -γ • (LinearMap.smulRight HopfAlgebra.SweedlerFour.cxHom HopfAlgebra.SweedlerFour.x +
    LinearMap.smulRight HopfAlgebra.SweedlerFour.cgxHom HopfAlgebra.SweedlerFour.gx)

/-- `PaperLib.HopfGroup.sweedlerCooperator γ` is a Rota–Baxter cooperator of weight $\gamma$ on
`HopfAlgebra.SweedlerFour K`. -/
theorem isRotaBaxterCooperator_sweedlerCooperator {K : Type*} [CommRing K] (γ : K) :
    IsRotaBaxterCooperator γ (Coalgebra.comul (R := K) (A := HopfAlgebra.SweedlerFour K))
      (sweedlerCooperator γ) := by
  let P : HopfAlgebra.SweedlerFour K →ₗ[K] HopfAlgebra.SweedlerFour K :=
    LinearMap.smulRight HopfAlgebra.SweedlerFour.cxHom HopfAlgebra.SweedlerFour.x +
      LinearMap.smulRight HopfAlgebra.SweedlerFour.cgxHom HopfAlgebra.SweedlerFour.gx
  have hP : IsRotaBaxterCooperator (-1 : K)
      (Coalgebra.comul (R := K) (A := HopfAlgebra.SweedlerFour K)) P := by
    rw [isRotaBaxterCooperator_iff_comp]
    exact HopfAlgebra.SweedlerFour.linearMap_ext
      (by simp [P, Algebra.TensorProduct.one_def]) (by simp [P])
      (by simp [P]; abel) (by simp [P]; abel)
  simpa [sweedlerCooperator, P] using hP.smul (-γ)

/-- `PaperLib.HopfGroup.sweedlerCooperator γ` commutes with the antipode of
`HopfAlgebra.SweedlerFour K`. -/
theorem sweedlerCooperator_comm_antipode {K : Type*} [CommRing K] (γ : K) :
    (sweedlerCooperator γ).comp (HopfAlgebra.antipode K) =
      (HopfAlgebra.antipode K).comp (sweedlerCooperator γ) :=
  HopfAlgebra.SweedlerFour.linearMap_ext (by simp [sweedlerCooperator])
    (by simp [sweedlerCooperator]) (by simp [sweedlerCooperator]) (by simp [sweedlerCooperator])

/-- Separation Rota–Baxter cooperator on `HopfAlgebra.SweedlerFour K` sending `1, g, gx ↦ 0` and
`x ↦ -γ • x`. -/
def sweedlerNonCommutingCooperator {K : Type*} [CommRing K] (γ : K) :
    HopfAlgebra.SweedlerFour K →ₗ[K] HopfAlgebra.SweedlerFour K :=
  -γ • LinearMap.smulRight HopfAlgebra.SweedlerFour.cxHom HopfAlgebra.SweedlerFour.x

/-- `PaperLib.HopfGroup.sweedlerNonCommutingCooperator γ` satisfies `IsRotaBaxterCooperator` of
weight
$\gamma$ on `HopfAlgebra.SweedlerFour K`. -/
theorem isRotaBaxterCooperator_sweedlerNonCommutingCooperator {K : Type*} [CommRing K] (γ : K) :
    IsRotaBaxterCooperator γ (Coalgebra.comul (R := K) (A := HopfAlgebra.SweedlerFour K))
      (sweedlerNonCommutingCooperator γ) := by
  let P : HopfAlgebra.SweedlerFour K →ₗ[K] HopfAlgebra.SweedlerFour K :=
    LinearMap.smulRight HopfAlgebra.SweedlerFour.cxHom HopfAlgebra.SweedlerFour.x
  have hP : IsRotaBaxterCooperator (-1 : K)
      (Coalgebra.comul (R := K) (A := HopfAlgebra.SweedlerFour K)) P := by
    rw [isRotaBaxterCooperator_iff_comp]
    exact HopfAlgebra.SweedlerFour.linearMap_ext
      (by simp [P, Algebra.TensorProduct.one_def]) (by simp [P])
      (by simp [P]; abel) (by simp [P])
  simpa [sweedlerNonCommutingCooperator, P] using hP.smul (-γ)

/-- Whenever $\gamma \neq 0$, `sweedlerNonCommutingCooperator γ` fails to commute with the antipode
of `HopfAlgebra.SweedlerFour K`. -/
theorem sweedlerNonCommutingCooperator_not_comm_antipode {K : Type*} [CommRing K] {γ : K}
    (hγ : γ ≠ 0) :
    (sweedlerNonCommutingCooperator γ).comp (HopfAlgebra.antipode K) ≠
      (HopfAlgebra.antipode K).comp (sweedlerNonCommutingCooperator γ) := by
  intro h
  have hcgx := congrArg HopfAlgebra.SweedlerFour.cgx
    (LinearMap.congr_fun h (HopfAlgebra.SweedlerFour.x : HopfAlgebra.SweedlerFour K))
  simp [sweedlerNonCommutingCooperator] at hcgx
  exact hγ hcgx.symm

/-- Separation witness: over any nontrivial commutative ring $K$ and group $\pi$, the counital
semi-Hopf group-coalgebra on `MonoidAlgebra K (WithOne PUnit)` admits no antipode extending it to
a `PaperLib.HopfGroup.HopfGroupCoalgebra`. -/
theorem not_exists_hopfGroupCoalgebra_monoidAlgebra_withOne (K π : Type*) [CommRing K]
    [Nontrivial K] [Group π] :
    ¬ ∃ H : HopfGroupCoalgebra K π (fun _ ↦ MonoidAlgebra K (WithOne PUnit)),
      H.toCounitalSemiHopfGroupCoalgebra =
        constCounitalSemiHopfGroupCoalgebra K π (MonoidAlgebra K (WithOne PUnit)) := by
  rintro ⟨H, hH⟩
  let qElem : MonoidAlgebra K (WithOne PUnit) := MonoidAlgebra.single idemTwoQ 1
  have hanti := H.mul_antipode_rTensor_inv 1 qElem
  have hcomul : H.comulAlgHom 1 1⁻¹ =
      Bialgebra.comulAlgHom K (MonoidAlgebra K (WithOne PUnit)) := by
    simpa using congrArg (fun S ↦ S.comulAlgHom 1 1⁻¹) hH
  have hcounit : H.counitAlgHom =
      Bialgebra.counitAlgHom K (MonoidAlgebra K (WithOne PUnit)) :=
    congrArg CounitalSemiHopfGroupCoalgebra.counitAlgHom hH
  rw [gradeCongr_const, hcomul, hcounit] at hanti
  have hprod : H.antipode 1 qElem * qElem = MonoidAlgebra.single 1 1 := by
    simpa [qElem] using hanti
  have h0 : (H.antipode 1 qElem * qElem).coeff 1 = 0 :=
    MonoidAlgebra.coeff_mul_single_of_forall_mul_ne 1 _ fun d ↦ by
      rcases eq_one_or_eq_idemTwoQ d with rfl | rfl <;> simpa using idemTwoQ_ne_one
  rw [hprod, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

end Witnesses

end PaperLib.HopfGroup
