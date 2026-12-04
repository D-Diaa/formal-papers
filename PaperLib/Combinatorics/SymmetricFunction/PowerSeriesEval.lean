module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra

/-!
# Formal Power-Series Specialization, Width Filtration, and Faà di Bruno Coproduct on `Λ_R`

This module develops three ring-general algebraic structures on `TauCeti.SymmetricFunction R`:

1. **Formal power-series evaluation (`SymPowerSeries.evalSeq`)**: for any sequence
   $(x_m)_{m \in \mathbb{N}}$ in $R\llbracket X \rrbracket$ satisfying the sublinear vanishing bound
   $[X^n] x_m = 0$ whenever $n \le m$, coefficientwise finite-alphabet specialization stabilizes and
   defines a canonical $R$-algebra homomorphism $\Lambda_R \to R\llbracket X \rrbracket$, compatible
   with ring homomorphisms $R \to S$ via `SymPowerSeries.mapSym`.
2. **Width filtration (`SymPowerSeries.widthFiltration`)**: the increasing $R$-submodule filtration
   $\mathrm{Fil}^W_n \Lambda_R$ spanned by Schur functions $s_\lambda$ whose Young diagram has first
   row length $\lambda_1 \le n$.
3. **Deformed Faà di Bruno coproduct (`SymPowerSeries.faaDiBrunoComul`)**: the graded $R$-algebra
   homomorphism $\Delta_F : \Lambda_R \to \Lambda_R \otimes_R \Lambda_R$ sending
   $e_l \mapsto \sum_{k=0}^{l} ([t^{l-k}] E(t)^{2k+1}) \otimes e_k$, together with its character
   convolution `SymPowerSeries.faaDiBrunoConv` and left winding endomorphism
   `SymPowerSeries.faaDiBrunoWinding`.

## Main declarations

- `SymPowerSeries.IsSublinearVanishing`, `SymPowerSeries.evalSeq`, `SymPowerSeries.coeff_evalSeq`,
  `SymPowerSeries.coeff_evalSeq_of_le`, `SymPowerSeries.coeff_evalSeq_of_stablePsum`,
  `SymPowerSeries.coeff_evalSeq_of_stableEsymm`, `SymPowerSeries.coeff_evalSeq_of_stableSchur`
- `SymPowerSeries.mapSym`, `SymPowerSeries.mapSym_of_stableEsymm`,
  `SymPowerSeries.specialization_mapSym`, `SymPowerSeries.map_evalSeq`
- `SymPowerSeries.widthFiltration`, `SymPowerSeries.widthFiltration_mono`,
  `SymPowerSeries.one_mem_widthFiltration_zero`,
  `SymPowerSeries.of_stableEsymm_mem_widthFiltration_one`
- `SymPowerSeries.esymmConv`, `SymPowerSeries.faaDiBrunoComul`,
  `SymPowerSeries.faaDiBrunoComul_of_stableEsymm`, `SymPowerSeries.faaDiBrunoConv`,
  `SymPowerSeries.faaDiBrunoWinding`, `SymPowerSeries.comp_faaDiBrunoWinding`
-/

public section

namespace SymPowerSeries

open TauCeti DirectSum Finset MvPolynomial TensorProduct
open TauCeti.SymmetricFunction
open scoped PowerSeries

/-! ### 1. Sublinear-vanishing formal power-series evaluation -/

section EvalSeq

variable {R : Type*} [CommSemiring R]

/-- A sequence $x : \mathbb{N} \to R\llbracket X \rrbracket$ has *sublinear vanishing* if
$[X^n] x_m = 0$ whenever $n \le m$ (equivalently $X^{m+1} \mid x_m$ for all $m \in \mathbb{N}$). -/
@[expose]
def IsSublinearVanishing (x : ℕ → R⟦X⟧) : Prop :=
  ∀ m n, n ≤ m → PowerSeries.coeff n (x m) = 0

/-- Definitional unfolding of `SymPowerSeries.IsSublinearVanishing`. -/
theorem isSublinearVanishing_def (x : ℕ → R⟦X⟧) :
    IsSublinearVanishing x ↔ ∀ m n, n ≤ m → PowerSeries.coeff n (x m) = 0 := Iff.rfl

@[simp, grind =]
theorem isSublinearVanishing_iff {x : ℕ → R⟦X⟧} :
    IsSublinearVanishing x ↔ ∀ m n, n ≤ m → PowerSeries.coeff n (x m) = 0 := Iff.rfl

/-- Every term of a sublinear-vanishing sequence has zero constant term. -/
theorem IsSublinearVanishing.constantCoeff_eq_zero {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x)
    (m : ℕ) : PowerSeries.constantCoeff (x m) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hx m 0 (Nat.zero_le m)

/-- Sublinear vanishing is preserved under applying a semiring homomorphism coefficientwise. -/
theorem IsSublinearVanishing.map {S : Type*} [CommSemiring S] {x : ℕ → R⟦X⟧}
    (hx : IsSublinearVanishing x) (φ : R →+* S) :
    IsSublinearVanishing (fun m ↦ PowerSeries.map φ (x m)) := by
  intro m n hnm
  rw [PowerSeries.coeff_map, hx m n hnm, map_zero]

private lemma coeff_aeval_snoc_zero_step {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x)
    {N d : ℕ} (hNd : N ≤ d) (p : MvPolynomial (Fin (d + 1)) R) :
    ∀ k ≤ N,
      PowerSeries.coeff k (aeval (fun i : Fin (d + 1) ↦ x i.1) p) =
        PowerSeries.coeff k
          (aeval (fun i : Fin d ↦ x i.1)
            (aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro k _
    simp
  | add p q ihp ihq =>
    intro k hk
    simp only [map_add, ihp k hk, ihq k hk]
  | mul_X p i ih =>
    intro k hk
    induction i using Fin.lastCases with
    | last =>
      have hL :
          aeval (fun i : Fin (d + 1) ↦ x i.1) (p * MvPolynomial.X (Fin.last d)) =
            aeval (fun i : Fin (d + 1) ↦ x i.1) p * x d := by simp
      have hR :
          aeval (fun i : Fin d ↦ x i.1)
              (aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)
                (p * MvPolynomial.X (Fin.last d))) = 0 := by simp
      rw [hL, hR, map_zero, PowerSeries.coeff_mul]
      refine sum_eq_zero fun ab hab ↦ ?_
      have hb : ab.2 ≤ d := by
        have hab_eq := mem_antidiagonal.mp hab
        omega
      rw [hx d ab.2 hb, mul_zero]
    | cast j =>
      have hL :
          aeval (fun i : Fin (d + 1) ↦ x i.1) (p * MvPolynomial.X j.castSucc) =
            aeval (fun i : Fin (d + 1) ↦ x i.1) p * x j.1 := by simp
      have hR :
          aeval (fun i : Fin d ↦ x i.1)
              (aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)
                (p * MvPolynomial.X j.castSucc)) =
            aeval (fun i : Fin d ↦ x i.1)
              (aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0) p) * x j.1 := by
        simp
      rw [hL, hR, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun ab hab ↦ ?_
      have ha : ab.1 ≤ N := by
        have hab_eq := mem_antidiagonal.mp hab
        omega
      rw [ih ab.1 ha]

private lemma coeff_specialization_stabilizes {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x)
    {N d : ℕ} (hNd : N ≤ d) (f : SymmetricFunction R) :
    PowerSeries.coeff N (aeval (fun i : Fin d ↦ x i.1) (specialization R d f)) =
      PowerSeries.coeff N (aeval (fun i : Fin N ↦ x i.1) (specialization R N f)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hNd
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, coeff_aeval_snoc_zero_step hx (Nat.le_add_right N t) _ N le_rfl,
      aeval_snoc_zero_specialization, ih (Nat.le_add_right N t)]

/-- Canonical $R$-algebra homomorphism $\Lambda_R \to R\llbracket X \rrbracket$ evaluating a
symmetric function at a sublinear-vanishing sequence $(x_m)_{m \in \mathbb{N}}$ of formal power
series. -/
noncomputable def evalSeq (x : ℕ → R⟦X⟧) (hx : IsSublinearVanishing x) :
    SymmetricFunction R →ₐ[R] R⟦X⟧ where
  toFun f := PowerSeries.mk fun N ↦
    PowerSeries.coeff N (aeval (fun i : Fin N ↦ x i.1) (specialization R N f))
  map_one' := by
    ext N
    simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext N
    rw [PowerSeries.coeff_mk, map_mul, map_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ab hab ↦ ?_
    have hab_eq := mem_antidiagonal.mp hab
    have ha : ab.1 ≤ N := by omega
    have hb : ab.2 ≤ N := by omega
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← coeff_specialization_stabilizes hx ha f,
      ← coeff_specialization_stabilizes hx hb g]
  map_zero' := by
    ext N
    simp
  map_add' f g := by
    ext N
    simp
  commutes' r := by
    ext N
    rw [PowerSeries.coeff_mk, AlgHom.commutes, AlgHom.commutes]

/-- Unfolding formula for `SymPowerSeries.evalSeq`. -/
theorem evalSeq_def {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x) (f : SymmetricFunction R) :
    evalSeq x hx f = PowerSeries.mk fun N ↦
      PowerSeries.coeff N (aeval (fun i : Fin N ↦ x i.1) (specialization R N f)) := by
  rw [evalSeq]; rfl

/-- Definitional formula for `[X^N] (evalSeq x hx f)`. -/
@[simp, grind =]
theorem coeff_evalSeq {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x) (N : ℕ)
    (f : SymmetricFunction R) :
    PowerSeries.coeff N (evalSeq x hx f) =
      PowerSeries.coeff N (aeval (fun i : Fin N ↦ x i.1) (specialization R N f)) := by
  rw [evalSeq_def, PowerSeries.coeff_mk]

/-- Stabilization: for every $d \ge N$, $[X^N] (\mathrm{evalSeq}\, x\, f)$ agrees with $[X^N]$ of
the finite-alphabet evaluation in $d$ variables. -/
theorem coeff_evalSeq_of_le {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x) {N d : ℕ} (hNd : N ≤ d)
    (f : SymmetricFunction R) :
    PowerSeries.coeff N (evalSeq x hx f) =
      PowerSeries.coeff N (aeval (fun i : Fin d ↦ x i.1) (specialization R d f)) := by
  rw [coeff_evalSeq, coeff_specialization_stabilizes hx hNd f]

/-- Every positive-degree homogeneous symmetric function evaluates to a power series with zero
constant term under `evalSeq`. -/
theorem constantCoeff_evalSeq_of_pos {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x) {n : ℕ}
    (hn : 0 < n) (f : stableSymmetricSubmodule R n) :
    PowerSeries.constantCoeff (evalSeq x hx (DirectSum.of _ n f)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalSeq, specialization_of]
  have h0 : (stableSymmetricProj R n 0 f : MvPolynomial (Fin 0) R) = 0 := by
    rw [eq_C_of_isEmpty (p := (stableSymmetricProj R n 0 f : MvPolynomial (Fin 0) R)),
      (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n 0 f).2).2.coeff_eq_zero
        (by simpa using hn.ne), C_0]
  rw [h0, map_zero, map_zero]

/-- Coefficient formula for evaluating a power-sum generator $p_r$ ($r \ge 1$) at a
sublinear-vanishing sequence: $[X^N] (\mathrm{evalSeq}\, x\, p_r) = \sum_{m=0}^{N-1} [X^N] x_m^r$.
-/
theorem coeff_evalSeq_of_stablePsum {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x) (N : ℕ) {r : ℕ}
    (hr : r ≠ 0) :
    PowerSeries.coeff N (evalSeq x hx (DirectSum.of _ r (stablePsum R hr))) =
      ∑ m ∈ range N, PowerSeries.coeff N (x m ^ r) := by
  rw [coeff_evalSeq, specialization_of, coe_stableSymmetricProj_stablePsum, MvPolynomial.psum,
    map_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, aeval_X]

/-- Coefficient formula for evaluating $e_r$ at a sublinear-vanishing sequence. -/
theorem coeff_evalSeq_of_stableEsymm {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x) (N r : ℕ) :
    PowerSeries.coeff N (evalSeq x hx (DirectSum.of _ r (stableEsymm R r))) =
      PowerSeries.coeff N (aeval (fun i : Fin N ↦ x i.1) (esymm (Fin N) R r)) := by
  rw [coeff_evalSeq, specialization_of, coe_stableSymmetricProj_stableEsymm]

/-- Coefficient formula for evaluating $s_\nu$ at a sublinear-vanishing sequence. -/
theorem coeff_evalSeq_of_stableSchur {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x) (N : ℕ)
    {n : ℕ} (ν : n.Partition) :
    PowerSeries.coeff N (evalSeq x hx (DirectSum.of _ n (stableSchur R ν))) =
      PowerSeries.coeff N (aeval (fun i : Fin N ↦ x i.1) (schurPoly (Fin N) R ν)) := by
  rw [coeff_evalSeq, specialization_of, coe_stableSymmetricProj_stableSchur]

end EvalSeq

/-! ### 2. Functorial ring change on `SymmetricFunction` -/

section MapSym

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Functorial ring homomorphism $\Lambda_R \to \Lambda_S$ induced by a ring homomorphism
$\varphi : R \to S$, sending $e_r \mapsto e_r$ and scalars $c \mapsto \varphi(c)$. -/
noncomputable def mapSym (φ : R →+* S) : SymmetricFunction R →+* SymmetricFunction S :=
  (SymmetricFunction.esymmAlgEquiv S).toAlgHom.toRingHom.comp
    ((MvPolynomial.map φ).comp (SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom.toRingHom)

/-- Definitional unfolding of `SymPowerSeries.mapSym`. -/
theorem mapSym_def (φ : R →+* S) :
    mapSym φ =
      (SymmetricFunction.esymmAlgEquiv S).toAlgHom.toRingHom.comp
        ((MvPolynomial.map φ).comp
          (SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom.toRingHom) := by
  rw [mapSym]

@[simp, grind =]
theorem mapSym_algebraMap (φ : R →+* S) (r : R) :
    mapSym φ (algebraMap R (SymmetricFunction R) r) = algebraMap S (SymmetricFunction S) (φ r) := by
  rw [mapSym_def]
  change SymmetricFunction.esymmAlgEquiv S
      (MvPolynomial.map φ ((SymmetricFunction.esymmAlgEquiv R).symm
        (algebraMap R (SymmetricFunction R) r))) =
    algebraMap S (SymmetricFunction S) (φ r)
  rw [(SymmetricFunction.esymmAlgEquiv R).symm.commutes, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, (SymmetricFunction.esymmAlgEquiv S).commutes]

@[simp, grind =]
theorem mapSym_of_stableEsymm (φ : R →+* S) (n : ℕ) :
    mapSym φ (DirectSum.of _ n (stableEsymm R n)) = DirectSum.of _ n (stableEsymm S n) := by
  cases n with
  | zero =>
    rw [stableEsymm_zero, stableEsymm_zero, of_stableSymmetricOne, of_stableSymmetricOne, map_one]
  | succ r =>
    rw [mapSym_def]
    change SymmetricFunction.esymmAlgEquiv S
        (MvPolynomial.map φ ((SymmetricFunction.esymmAlgEquiv R).symm
          (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))))) = _
    simp [SymmetricFunction.esymmAlgEquiv_apply]

/-- Finite-alphabet specialization commutes with `mapSym`. -/
theorem specialization_mapSym (φ : R →+* S) (d : ℕ) (f : SymmetricFunction R) :
    specialization S d (mapSym φ f) = MvPolynomial.map φ (specialization R d f) := by
  let lhs : MvPolynomial ℕ R →+* MvPolynomial (Fin d) S :=
    ((specialization S d).toRingHom.comp (mapSym φ)).comp
      (SymmetricFunction.esymmAlgEquiv R).toAlgHom.toRingHom
  let rhs : MvPolynomial ℕ R →+* MvPolynomial (Fin d) S :=
    (MvPolynomial.map φ).comp ((specialization R d).toRingHom.comp
      (SymmetricFunction.esymmAlgEquiv R).toAlgHom.toRingHom)
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change specialization S d (mapSym φ (SymmetricFunction.esymmAlgEquiv R (MvPolynomial.C r))) =
        MvPolynomial.map φ
          (specialization R d (SymmetricFunction.esymmAlgEquiv R (MvPolynomial.C r)))
      have hC : (MvPolynomial.C r : MvPolynomial ℕ R) = algebraMap R (MvPolynomial ℕ R) r := rfl
      rw [hC, (SymmetricFunction.esymmAlgEquiv R).commutes, mapSym_algebraMap,
        (specialization S d).commutes, (specialization R d).commutes]
      simp
    · intro k
      change specialization S d (mapSym φ (SymmetricFunction.esymmAlgEquiv R (MvPolynomial.X k))) =
        MvPolynomial.map φ
          (specialization R d (SymmetricFunction.esymmAlgEquiv R (MvPolynomial.X k)))
      simp [SymmetricFunction.esymmAlgEquiv_apply, MvPolynomial.map_esymm]
  obtain ⟨p, rfl⟩ := (SymmetricFunction.esymmAlgEquiv R).surjective f
  exact DFunLike.congr_fun heq p

/-- Naturality of `evalSeq` under ring homomorphisms $\varphi : R \to S$. -/
theorem map_evalSeq (φ : R →+* S) {x : ℕ → R⟦X⟧} (hx : IsSublinearVanishing x)
    (f : SymmetricFunction R) :
    PowerSeries.map φ (evalSeq x hx f) =
      evalSeq (fun m ↦ PowerSeries.map φ (x m)) (hx.map φ) (mapSym φ f) := by
  ext N
  rw [coeff_evalSeq, specialization_mapSym]
  have hhom :
      (PowerSeries.map φ).comp (aeval (fun i : Fin N ↦ x i.1)).toRingHom =
        (aeval (fun i : Fin N ↦ PowerSeries.map φ (x i.1))).toRingHom.comp
          (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have hstep := DFunLike.congr_fun hhom (specialization R N f)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hstep
  rw [← hstep, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_evalSeq]

/-- `mapSym` preserves Schur functions $s_\nu$. -/
@[simp]
theorem mapSym_of_stableSchur (φ : R →+* S) {n : ℕ} (ν : n.Partition) :
    mapSym φ (DirectSum.of _ n (stableSchur R ν)) = DirectSum.of _ n (stableSchur S ν) := by
  refine ext_specialization fun d ↦ ?_
  rw [specialization_mapSym, specialization_of, specialization_of,
    coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
    TauCeti.map_schurPoly]

/-- `mapSym` preserves positive-degree power sums $p_r$. -/
@[simp]
theorem mapSym_of_stablePsum (φ : R →+* S) {r : ℕ} (hr : r ≠ 0) :
    mapSym φ (DirectSum.of _ r (stablePsum R hr)) = DirectSum.of _ r (stablePsum S hr) := by
  refine ext_specialization fun d ↦ ?_
  rw [specialization_mapSym, specialization_of, specialization_of,
    coe_stableSymmetricProj_stablePsum, coe_stableSymmetricProj_stablePsum, MvPolynomial.psum,
    MvPolynomial.psum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp

end MapSym

/-! ### 3. Width filtration on `SymmetricFunction` -/

section WidthFiltration

variable (R : Type*) [CommRing R]

/-- The *width filtration* $\mathrm{Fil}^W_n \Lambda_R \subseteq \Lambda_R$ spanned over $R$ by all
Schur functions $s_\lambda$ whose Young diagram has first row length $\lambda_1 \le n$. -/
@[expose]
noncomputable def widthFiltration (n : ℕ) : Submodule R (SymmetricFunction R) :=
  Submodule.span R
    {f : SymmetricFunction R |
      ∃ μ : YoungDiagram, μ.rowLen 0 ≤ n ∧
        f = DirectSum.of _ μ.card (stableSchur R (shapePartition μ))}

/-- Unfolding identity for `SymPowerSeries.widthFiltration`. -/
theorem widthFiltration_def (n : ℕ) :
    widthFiltration R n =
      Submodule.span R
        {f : SymmetricFunction R |
          ∃ μ : YoungDiagram, μ.rowLen 0 ≤ n ∧
            f = DirectSum.of _ μ.card (stableSchur R (shapePartition μ))} := rfl

variable {R}

/-- Every Schur function $s_\mu$ with $\mu_1 \le n$ lies in `widthFiltration R n`. -/
theorem of_shapePartition_mem_widthFiltration {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen 0 ≤ n) :
    (DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) : SymmetricFunction R) ∈
      widthFiltration R n :=
  Submodule.subset_span ⟨μ, hμ, rfl⟩

/-- Monotonicity of the width filtration: $\mathrm{Fil}^W_m \Lambda_R \subseteq
\mathrm{Fil}^W_n \Lambda_R$ for $m \le n$. -/
theorem widthFiltration_mono {m n : ℕ} (hmn : m ≤ n) :
    widthFiltration R m ≤ widthFiltration R n :=
  Submodule.span_mono fun _ ⟨μ, hμ, hf⟩ ↦ ⟨μ, hμ.trans hmn, hf⟩

/-- The unit $1 = s_\varnothing$ belongs to $\mathrm{Fil}^W_0 \Lambda_R$. -/
theorem one_mem_widthFiltration_zero : (1 : SymmetricFunction R) ∈ widthFiltration R 0 := by
  have hbot : (⊥ : YoungDiagram).rowLen 0 ≤ 0 := by simp
  have hone :
      (DirectSum.of _ (⊥ : YoungDiagram).card
          (stableSchur R (shapePartition ⊥)) : SymmetricFunction R) = 1 := by
    refine ext_specialization fun d ↦ ?_
    rw [specialization_of, coe_stableSymmetricProj_stableSchur, map_one,
      TauCeti.schurPoly_eq_rename, TauCeti.ofPartition_shapePartition]
    simp
  rw [← hone]
  exact of_shapePartition_mem_widthFiltration hbot

/-- Every elementary symmetric function $e_r = s_{(1^r)}$ has width at most $1$ and therefore
belongs to $\mathrm{Fil}^W_1 \Lambda_R$. -/
theorem of_stableEsymm_mem_widthFiltration_one (r : ℕ) :
    (DirectSum.of _ r (stableEsymm R r) : SymmetricFunction R) ∈ widthFiltration R 1 := by
  let μ : YoungDiagram := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)
  have hrow : μ.rowLen 0 ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one r 0
  have heq :
      (DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) : SymmetricFunction R) =
        DirectSum.of _ r (stableEsymm R r) := by
    refine ext_specialization fun d ↦ ?_
    rw [specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
      coe_stableSymmetricProj_stableEsymm, TauCeti.schurPoly_eq_rename,
      TauCeti.ofPartition_shapePartition,
      show μ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r) from rfl,
      ← TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_ones]
  rw [← heq]
  exact of_shapePartition_mem_widthFiltration hrow

end WidthFiltration

/-! ### 4. Deformed Faà di Bruno coproduct (Foissy parameter `-2`) -/

section FaaDiBruno

variable (R : Type*) [CommRing R]

/-- Iterated elementary convolution $\Xi^{(N)}_m = [t^m] E(t)^N = \sum_{a_1+\dots+a_N=m}
e_{a_1}\cdots e_{a_N}$ in $\Lambda_R$. -/
@[expose]
noncomputable def esymmConv : ℕ → ℕ → SymmetricFunction R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, m =>
    ∑ k ∈ range (m + 1), esymmConv N (m - k) * DirectSum.of _ k (stableEsymm R k)

/-- Definitional base case $\Xi^{(0)}_0 = 1$. -/
theorem esymmConv_def_zero : esymmConv R 0 0 = 1 := rfl

@[simp, grind =]
theorem esymmConv_zero_zero : esymmConv R 0 0 = 1 := rfl

@[simp, grind =]
theorem esymmConv_zero_succ (m : ℕ) : esymmConv R 0 (m + 1) = 0 := rfl

/-- Recursive convolution identity $\Xi^{(N+1)}_m = \sum_{k=0}^m \Xi^{(N)}_{m-k} e_k$. -/
@[grind =]
theorem esymmConv_succ (N m : ℕ) :
    esymmConv R (N + 1) m =
      ∑ k ∈ range (m + 1), esymmConv R N (m - k) * DirectSum.of _ k (stableEsymm R k) := rfl

@[simp, grind =]
theorem esymmConv_zero_right (N : ℕ) : esymmConv R N 0 = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [esymmConv_succ, sum_range_one, Nat.sub_zero, ih, stableEsymm_zero, of_stableSymmetricOne,
      mul_one]

@[simp, grind =]
theorem esymmConv_one_left (m : ℕ) :
    esymmConv R 1 m = DirectSum.of _ m (stableEsymm R m) := by
  rw [esymmConv_succ, sum_eq_single m]
  · rw [Nat.sub_self, esymmConv_zero_zero, one_mul]
  · intro k hk hkm
    have hlt : k < m := by rw [mem_range] at hk; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
    rw [hd, esymmConv_zero_succ, zero_mul]
  · intro hm
    exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm

/-- The deformed Faà di Bruno coproduct $\Delta_F : \Lambda_R \to \Lambda_R \otimes_R \Lambda_R$
at parameter $\gamma = -2$, defined as the unique $R$-algebra homomorphism sending
$e_l \mapsto \sum_{k=0}^{l} \Xi^{(2k+1)}_{l-k} \otimes e_k$. -/
@[expose]
noncomputable def faaDiBrunoComul :
    SymmetricFunction R →ₐ[R] SymmetricFunction R ⊗[R] SymmetricFunction R :=
  (MvPolynomial.aeval fun r : ℕ ↦
      ∑ k ∈ range (r + 2),
        esymmConv R (2 * k + 1) (r + 1 - k) ⊗ₜ[R]
          (DirectSum.of _ k (stableEsymm R k) : SymmetricFunction R)).comp
    (SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom

/-- Definitional unfolding of `SymPowerSeries.faaDiBrunoComul`. -/
theorem faaDiBrunoComul_def :
    faaDiBrunoComul R =
      (MvPolynomial.aeval fun r : ℕ ↦
          ∑ k ∈ range (r + 2),
            esymmConv R (2 * k + 1) (r + 1 - k) ⊗ₜ[R]
              (DirectSum.of _ k (stableEsymm R k) : SymmetricFunction R)).comp
        (SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom := rfl

/-- Generator action $\Delta_F(e_l) = \sum_{k=0}^{l} \Xi^{(2k+1)}_{l-k} \otimes e_k$ for all
$l \in \mathbb{N}$. -/
@[simp, grind =]
theorem faaDiBrunoComul_of_stableEsymm (l : ℕ) :
    faaDiBrunoComul R (DirectSum.of _ l (stableEsymm R l)) =
      ∑ k ∈ range (l + 1),
        esymmConv R (2 * k + 1) (l - k) ⊗ₜ[R]
          (DirectSum.of _ k (stableEsymm R k) : SymmetricFunction R) := by
  cases l with
  | zero =>
    rw [stableEsymm_zero, of_stableSymmetricOne, map_one, sum_range_one, Nat.mul_zero, zero_add,
      Nat.sub_zero, esymmConv_one_left, stableEsymm_zero, of_stableSymmetricOne,
      Algebra.TensorProduct.one_def]
  | succ r =>
    rw [faaDiBrunoComul_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      SymmetricFunction.esymmAlgEquiv_symm_of_stableEsymm, aeval_X]

variable {R}

/-- Convolution $\varphi \star_F \psi := m_A \circ (\varphi \otimes \psi) \circ \Delta_F$ of two
$R$-algebra homomorphisms $\Lambda_R \to A$ into a commutative $R$-algebra $A$. -/
@[expose]
noncomputable def faaDiBrunoConv {A : Type*} [CommRing A] [Algebra R A]
    (φ ψ : SymmetricFunction R →ₐ[R] A) : SymmetricFunction R →ₐ[R] A :=
  (Algebra.TensorProduct.lift φ ψ fun _ _ ↦ Commute.all _ _).comp (faaDiBrunoComul R)

/-- Unfolding identity for `SymPowerSeries.faaDiBrunoConv`. -/
theorem faaDiBrunoConv_def {A : Type*} [CommRing A] [Algebra R A]
    (φ ψ : SymmetricFunction R →ₐ[R] A) :
    faaDiBrunoConv φ ψ =
      (Algebra.TensorProduct.lift φ ψ fun _ _ ↦ Commute.all _ _).comp (faaDiBrunoComul R) := rfl

/-- Left winding endomorphism $T_\varphi := (\varphi \otimes \mathrm{id}) \circ \Delta_F :
\Lambda_R \to \Lambda_R$ associated with an $R$-algebra character $\varphi : \Lambda_R \to R$. -/
@[expose]
noncomputable def faaDiBrunoWinding (φ : SymmetricFunction R →ₐ[R] R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  faaDiBrunoConv ((Algebra.ofId R (SymmetricFunction R)).comp φ) (.id R (SymmetricFunction R))

/-- Unfolding identity for `SymPowerSeries.faaDiBrunoWinding`. -/
theorem faaDiBrunoWinding_def (φ : SymmetricFunction R →ₐ[R] R) :
    faaDiBrunoWinding φ =
      faaDiBrunoConv ((Algebra.ofId R (SymmetricFunction R)).comp φ)
        (.id R (SymmetricFunction R)) := rfl

/-- Specializing $T_\varphi(f)$ along $\psi : \Lambda_R \to A$ recovers the Faà di Bruno
convolution $(\varphi \star_F \psi)(f)$. -/
@[simp]
theorem comp_faaDiBrunoWinding {A : Type*} [CommRing A] [Algebra R A]
    (φ : SymmetricFunction R →ₐ[R] R) (ψ : SymmetricFunction R →ₐ[R] A) :
    ψ.comp (faaDiBrunoWinding φ) =
      faaDiBrunoConv ((Algebra.ofId R A).comp φ) ψ := by
  refine algHom_ext fun r ↦ ?_
  simp only [AlgHom.comp_apply, faaDiBrunoWinding_def, faaDiBrunoConv_def,
    faaDiBrunoComul_of_stableEsymm, map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
    Algebra.ofId_apply, map_mul, ψ.commutes]

end FaaDiBruno

end SymPowerSeries
