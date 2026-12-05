module

public import PaperLib.NumberTheory.NumberField.CohenLenstra.HallIdentity
public import PaperLib.NumberTheory.NumberField.CohenLenstra.PadicHaarMeasure
public import Mathlib.Probability.ConditionalProbability

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Nakayama
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Cokernel Flag Distributions for $p$-Adic Haar Random Matrix Products

Building on `PaperLib.NumberTheory.NumberField.CohenLenstra.PadicHaarMeasure`, this module proves
the exact finite-$n$ and asymptotic Cohen--Lenstra distributions for cokernel flags of independent
Haar random matrices in $M_n(\mathbb{Z}_p)$, following Friedman and Washington (1989) and
Huang (2025, *Forum Mathematicum*):

1. **Mod-$p^N$ reduction identity**: if $p^{N-1} G = 0$ ($N \ge 1$), the $\mathbb{Z}_p$-cokernel
   flag is isomorphic to $(G, H_\bullet)$ iff the mod-$p^N$ cokernel flag is.
2. **Exact finite-$n$ flag formula & Cohen--Lenstra limit**: for any finite abelian $p$-group $G$
   and flag $0 = H_0 \le \cdots \le H_k = G$, the Haar probability of $(G, H_\bullet)$ equals
   $|\mathrm{Aut}(G, H_\bullet)|^{-1}(|\mathrm{Surj}(\mathbb{Z}^n, G)|/|G|^n)\eta_n(p)^k$,
   converging as $n \to \infty$ to $|\mathrm{Aut}(G, H_\bullet)|^{-1}\eta_\infty(p)^k$.
3. **Two-matrix conditional cokernel formula**: exact finite-$n$ joint and conditional cokernel
   probabilities in terms of `hallSubgroupCount G H K`.

## Main declarations

* `PaperLib.NumberTheory.CohenLenstra.CokernelFlagIsoEvent`,
  `PaperLib.NumberTheory.CohenLenstra.ModCokernelFlagIsoEvent`,
  `PaperLib.NumberTheory.CohenLenstra.cokernelFlagIsoEvent_iff_modCokernelFlagIsoEvent`,
  `PaperLib.NumberTheory.CohenLenstra.pi_padicMatrixHaarProb_real_cokernelFlagIsoEvent_eq_uniform`:
  flag events & mod-$p^N$ reduction.
* `PaperLib.NumberTheory.CohenLenstra.pi_padicMatrixHaarProb_real_cokernelFlagIsoEvent`,
  `PaperLib.NumberTheory.CohenLenstra.tendsto_pi_padicMatrixHaarProb_real_cokernelFlagIsoEvent`:
  exact finite-$n$ flag formula & Cohen--Lenstra limit.
* `PaperLib.NumberTheory.CohenLenstra.padicMatrixHaarProb_real_cokernel_equiv`,
  `PaperLib.NumberTheory.CohenLenstra.hallSubgroupCount`,
  `PaperLib.NumberTheory.CohenLenstra.pi_padicMatrixHaarProb_two_real_joint`,
  `PaperLib.NumberTheory.CohenLenstra.cond_pi_padicMatrixHaarProb_two_real`:
  flag & conditional formulas.

## References

* E. Friedman and L. C. Washington, *On the distribution of divisor class groups of curves over a
  finite field*, Théorie des Nombres (Quebec, PQ, 1987), de Gruyter, 1989, pp. 227--239.
* Y. Huang, *Cokernels of products of random $p$-adic matrices*, Forum Math. (2025).
-/

public section

namespace PaperLib.NumberTheory.CohenLenstra

open PaperLib.AddCommGroup Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

private abbrev MatP (p n : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) ℤ_[p]

private abbrev MatZ (a n : ℕ) := Matrix (Fin n) (Fin n) (ZMod a)

private abbrev VecP (p n : ℕ) [Fact p.Prime] := Fin n → ℤ_[p]

private abbrev SurjFree (n : ℕ) (A : Type*) [AddCommGroup A] :=
  {φ : (Fin n → ℤ) →+ A // Function.Surjective φ}

private abbrev FlagAut (G : Type*) [AddCommGroup G] {k : ℕ} (H : Fin (k + 1) → AddSubgroup G) :=
  {α : G ≃+ G // ∀ j, (H j).map α.toAddMonoidHom = H j}

private noncomputable def etaProd (p n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹)

private noncomputable abbrev redMat {p n : ℕ} [Fact p.Prime] (m : ℕ) (A : MatP p n) :
    MatZ (p ^ m) n := A.map (PadicInt.toZModPow m)

private lemma redMat_mul {p n : ℕ} [Fact p.Prime] (m : ℕ) (A B : MatP p n) :
    redMat m (A * B) = redMat m A * redMat m B := by ext; simp [redMat, Matrix.mul_apply]

private noncomputable abbrev piHaar (p k n : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : Measure (Fin k → MatP p n) :=
  Measure.pi fun _ : Fin k ↦ padicMatrixHaarProb p n

private lemma prod_ofFn_succ {α : Type*} [Monoid α] {k : ℕ} (M : Fin k → α) (i : Fin k) :
    (List.ofFn (fun t : Fin (i.1 + 1) ↦ M ⟨t.1, by omega⟩)).prod =
      (List.ofFn (fun t : Fin i.1 ↦ M ⟨t.1, by omega⟩)).prod * M i := by
  rw [← List.prod_singleton (x := M i), ← List.prod_append]
  congr 1; refine List.ext_getElem (by simp) fun r hr₁ _ ↦ ?_; rw [List.getElem_ofFn]
  by_cases hlt : r < i.1
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
  · obtain rfl : r = i.1 := by simp at hr₁; omega
    simp [List.getElem_append_right]

private noncomputable def zmodPowVecHom (p n N : ℕ) [Fact p.Prime] :
    VecP p n →+ (Fin n → ZMod (p ^ N)) :=
  AddMonoidHom.mk' (fun v i ↦ PadicInt.toZModPow N (v i)) fun _ _ ↦ by funext i; simp

private lemma surjective_zmodPowVecHom (p n N : ℕ) [Fact p.Prime] [NeZero (p ^ N)] :
    Function.Surjective (zmodPowVecHom p n N) :=
  fun w ↦ ⟨fun i ↦ ((w i).val : ℤ_[p]), funext fun i ↦ by simp [zmodPowVecHom]⟩

private lemma zmodPowVecHom_mulVec {p n N : ℕ} [Fact p.Prime] (X : MatP p n) (x : VecP p n) :
    zmodPowVecHom p n N (X.mulVec x) = (redMat N X).mulVec (zmodPowVecHom p n N x) :=
  funext fun i ↦ by simp [zmodPowVecHom, redMat, Matrix.mulVec, dotProduct]

private lemma zmodPowVecHom_nsmul_self {p n N : ℕ} [Fact p.Prime] (u : VecP p n) :
    zmodPowVecHom p n N ((p ^ N) • u) = 0 := funext fun i ↦ by
  change PadicInt.toZModPow N ((p ^ N) • u i) = 0; rw [nsmul_eq_mul, Nat.cast_pow]
  exact (PadicInt.toZModPow_eq_zero_iff_dvd N _).mpr ⟨_, rfl⟩

private lemma exists_nsmul_eq_of_zmodPowVecHom_eq_zero {p n N : ℕ} [Fact p.Prime]
    {v : VecP p n} (hv : zmodPowVecHom p n N v = 0) : ∃ u : VecP p n, v = (p ^ N) • u := by
  choose u hu using fun i ↦ (PadicInt.toZModPow_eq_zero_iff_dvd N (v i)).mp (congr_fun hv i)
  exact ⟨u, funext fun i ↦ by rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]; exact hu i⟩

/-! ### 1. Cokernel flag isomorphism events and mod-$p^N$ reduction identity -/

section ModReduction

private lemma addSubgroup_map_symm {A B : Type*} [AddCommGroup A] [AddCommGroup B] (α : A ≃+ B)
    (S : AddSubgroup A) : (S.map α.toAddMonoidHom).map α.symm.toAddMonoidHom = S := by
  ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ (α.symm_apply_apply y ▸ hyx) ▸ hy,
    fun hx ↦ ⟨α x, ⟨x, hx, rfl⟩, α.symm_apply_apply x⟩⟩

private lemma addSubgroup_map_top {A B : Type*} [AddCommGroup A] [AddCommGroup B] (α : A ≃+ B) :
    (⊤ : AddSubgroup A).map α.toAddMonoidHom = ⊤ :=
  eq_top_iff.mpr fun b _ ↦ ⟨α.symm b, trivial, α.apply_symm_apply b⟩

private lemma addSubgroup_map_trans {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (e₁ : A ≃+ B) (e₂ : B ≃+ C) (S : AddSubgroup A) :
    S.map (e₁.trans e₂).toAddMonoidHom = (S.map e₁.toAddMonoidHom).map e₂.toAddMonoidHom := by
  ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_trans,
    Function.comp_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨e₁ y, ⟨y, hy, rfl⟩, hyx⟩, fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ⟨y, hy, hyx⟩⟩

private def addEquivMapSubgroup {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (N : AddSubgroup A) : N ≃+ N.map e.toAddMonoidHom where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, let ⟨x, hx, h⟩ := y.2; (e.symm_apply_apply x ▸ congrArg e.symm h) ▸ hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add e _ _)

private def addSubgroupCongr {A : Type*} [AddCommGroup A] {N M : AddSubgroup A} (h : N = M) :
    N ≃+ M where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Event that the cokernel flag of the partial products of $M$ over $\mathbb{Z}_p$ is isomorphic
to the pair $(G, H_\bullet)$, i.e., there exists an additive isomorphism
$e : \mathrm{cok}(M_0 \cdots M_{k-1}) \simeq_+ G$ carrying the $j$-th flag step onto $H_j$ for all
$j$. -/
def CokernelFlagIsoEvent {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p])
    (G : Type*) [AddCommGroup G] (H : Fin (k + 1) → AddSubgroup G) : Prop :=
  ∃ e : padicMatrixCokernel (padicPartialProd M (Fin.last k)) ≃+ G,
    ∀ j : Fin (k + 1), (padicCokernelFlagStep M j).map e.toAddMonoidHom = H j

/-- Definitional unfolding of `CokernelFlagIsoEvent`. -/
theorem cokernelFlagIsoEvent_def {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p])
    (G : Type*) [AddCommGroup G] (H : Fin (k + 1) → AddSubgroup G) :
    CokernelFlagIsoEvent M G H =
      (∃ e : padicMatrixCokernel (padicPartialProd M (Fin.last k)) ≃+ G,
        ∀ j : Fin (k + 1), (padicCokernelFlagStep M j).map e.toAddMonoidHom = H j) := by rfl

theorem cokernelFlagIsoEvent_iff {p : ℕ} [Fact p.Prime] {k n : ℕ}
    {M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p]}
    {G : Type*} [AddCommGroup G] {H : Fin (k + 1) → AddSubgroup G} :
    CokernelFlagIsoEvent M G H ↔
      ∃ e : padicMatrixCokernel (padicPartialProd M (Fin.last k)) ≃+ G,
        ∀ j : Fin (k + 1), (padicCokernelFlagStep M j).map e.toAddMonoidHom = H j := by rfl

/-- Column span of an $n \times n$ matrix over $\mathbb{Z}/a\mathbb{Z}$. -/
def zmodMatrixColSpan {a n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod a)) : Submodule (ZMod a) (Fin n → ZMod a) :=
  LinearMap.range (Matrix.mulVecLin A)

/-- Definitional unfolding of `zmodMatrixColSpan`. -/
theorem zmodMatrixColSpan_def {a n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod a)) :
    zmodMatrixColSpan A = LinearMap.range (Matrix.mulVecLin A) := by rfl

theorem mem_zmodMatrixColSpan_iff {a n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod a)} {v : Fin n → ZMod a} :
    v ∈ zmodMatrixColSpan A ↔ ∃ x : Fin n → ZMod a, A.mulVec x = v := by
  exact LinearMap.mem_range

@[simp] theorem zmodMatrixColSpan_one {a n : ℕ} :
    zmodMatrixColSpan (1 : Matrix (Fin n) (Fin n) (ZMod a)) = ⊤ := by
  rw [zmodMatrixColSpan_def, Matrix.mulVecLin_one, LinearMap.range_id]

/-- Cokernel $(\mathbb{Z}/a\mathbb{Z})^n / \mathrm{colSpan}(A)$ of a matrix over
$\mathbb{Z}/a\mathbb{Z}$. -/
abbrev zmodMatrixCokernel {a n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod a)) : Type :=
  (Fin n → ZMod a) ⧸ zmodMatrixColSpan A

/-- The $j$-th partial product $M_0 M_1 \cdots M_{j-1}$ of a $k$-tuple of $n \times n$ matrices
over $\mathbb{Z}/a\mathbb{Z}$. -/
def zmodPartialProd {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) (j : Fin (k + 1)) :
    Matrix (Fin n) (Fin n) (ZMod a) :=
  (List.ofFn (fun i : Fin j.1 ↦ M ⟨i.1, by omega⟩)).prod

/-- Definitional unfolding of `zmodPartialProd`. -/
theorem zmodPartialProd_def {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) (j : Fin (k + 1)) :
    zmodPartialProd M j = (List.ofFn (fun i : Fin j.1 ↦ M ⟨i.1, by omega⟩)).prod := by rfl

@[simp] theorem zmodPartialProd_zero {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) : zmodPartialProd M 0 = 1 := by
  simp [zmodPartialProd_def]

@[simp] theorem zmodPartialProd_succ {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) (i : Fin k) :
    zmodPartialProd M i.succ = zmodPartialProd M i.castSucc * M i := by exact prod_ofFn_succ M i

/-- The $j$-th subgroup in the ascending cokernel flag of a matrix tuple over
$\mathbb{Z}/a\mathbb{Z}$. -/
def zmodCokernelFlagStep {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) (j : Fin (k + 1)) :
    AddSubgroup (zmodMatrixCokernel (zmodPartialProd M (Fin.last k))) :=
  ((zmodMatrixColSpan (zmodPartialProd M (Fin.rev j))).map
    (zmodMatrixColSpan (zmodPartialProd M (Fin.last k))).mkQ).toAddSubgroup

/-- Definitional unfolding of `zmodCokernelFlagStep`. -/
theorem zmodCokernelFlagStep_def {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) (j : Fin (k + 1)) :
    zmodCokernelFlagStep M j =
      ((zmodMatrixColSpan (zmodPartialProd M (Fin.rev j))).map
        (zmodMatrixColSpan (zmodPartialProd M (Fin.last k))).mkQ).toAddSubgroup := by rfl

@[simp] theorem zmodCokernelFlagStep_zero {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) : zmodCokernelFlagStep M 0 = ⊥ := by
  rw [zmodCokernelFlagStep_def, Fin.rev_zero, Submodule.mkQ_map_self, Submodule.bot_toAddSubgroup]

@[simp] theorem zmodCokernelFlagStep_last {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)) : zmodCokernelFlagStep M (Fin.last k) = ⊤ := by
  rw [zmodCokernelFlagStep_def, Fin.rev_last, zmodPartialProd_zero, zmodMatrixColSpan_one,
    Submodule.map_top, Submodule.range_mkQ, Submodule.top_toAddSubgroup]

/-- Event that the mod-$a$ cokernel flag of $M$ is isomorphic to $(G, H_\bullet)$. -/
def ModCokernelFlagIsoEvent {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a))
    (G : Type*) [AddCommGroup G] (H : Fin (k + 1) → AddSubgroup G) : Prop :=
  ∃ e : zmodMatrixCokernel (zmodPartialProd M (Fin.last k)) ≃+ G,
    ∀ j : Fin (k + 1), (zmodCokernelFlagStep M j).map e.toAddMonoidHom = H j

/-- Definitional unfolding of `ModCokernelFlagIsoEvent`. -/
theorem modCokernelFlagIsoEvent_def {a k n : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) (ZMod a))
    (G : Type*) [AddCommGroup G] (H : Fin (k + 1) → AddSubgroup G) :
    ModCokernelFlagIsoEvent M G H =
      (∃ e : zmodMatrixCokernel (zmodPartialProd M (Fin.last k)) ≃+ G,
        ∀ j : Fin (k + 1), (zmodCokernelFlagStep M j).map e.toAddMonoidHom = H j) := by rfl

theorem modCokernelFlagIsoEvent_iff {a k n : ℕ}
    {M : Fin k → Matrix (Fin n) (Fin n) (ZMod a)}
    {G : Type*} [AddCommGroup G] {H : Fin (k + 1) → AddSubgroup G} :
    ModCokernelFlagIsoEvent M G H ↔
      ∃ e : zmodMatrixCokernel (zmodPartialProd M (Fin.last k)) ≃+ G,
        ∀ j : Fin (k + 1), (zmodCokernelFlagStep M j).map e.toAddMonoidHom = H j := by rfl

private lemma zmodPartialProd_map_toZModPow {p k n N : ℕ} [Fact p.Prime]
    (B : Fin k → MatP p n) (j : Fin (k + 1)) :
    zmodPartialProd (fun i ↦ redMat N (B i)) j = redMat N (padicPartialProd B j) := by
  induction j using Fin.induction with
  | zero => rw [zmodPartialProd_zero, padicPartialProd_zero]; ext a b; simp [Matrix.one_apply]
  | succ i ih => rw [zmodPartialProd_succ, padicPartialProd_succ, ih, redMat_mul]

/-- **Deterministic mod-$p^N$ cokernel flag equivalence**: if $1 \le N$ and $p^{N-1} G = 0$, then
for every tuple $B \in M_n(\mathbb{Z}_p)^k$, the $\mathbb{Z}_p$-cokernel flag of $B$ is isomorphic
to $(G, H_\bullet)$ if and only if the mod-$p^N$ cokernel flag of $B \bmod p^N$ is isomorphic to
$(G, H_\bullet)$. -/
theorem cokernelFlagIsoEvent_iff_modCokernelFlagIsoEvent {p k n N : ℕ} [Fact p.Prime]
    (hN : 1 ≤ N) (B : Fin k → Matrix (Fin n) (Fin n) ℤ_[p])
    (G : Type*) [AddCommGroup G] (hexp : ∀ g : G, (p ^ (N - 1)) • g = 0)
    (H : Fin (k + 1) → AddSubgroup G) :
    CokernelFlagIsoEvent B G H ↔
      ModCokernelFlagIsoEvent (fun i ↦ (B i).map (PadicInt.toZModPow N)) G H := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  let BN := fun i ↦ redMat N (B i)
  let A := padicPartialProd B (Fin.last k); let AN := zmodPartialProd BN (Fin.last k)
  have hAN : AN = redMat N A := zmodPartialProd_map_toZModPow B (Fin.last k)
  let qN := zmodPowVecHom p n N; have hqN_surj := surjective_zmodPowVecHom p n N
  let mkAN := (zmodMatrixColSpan AN).mkQ.toAddMonoidHom
  let π : padicMatrixCokernel A →+ zmodMatrixCokernel AN :=
    QuotientAddGroup.lift (padicMatrixColSpan A).toAddSubgroup (mkAN.comp qN) fun v hv ↦ by
      rcases mem_padicMatrixColSpan_iff.mp hv with ⟨x, rfl⟩
      change (zmodMatrixColSpan AN).mkQ (qN (A.mulVec x)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, zmodPowVecHom_mulVec, ← hAN]
      exact mem_zmodMatrixColSpan_iff.mpr ⟨qN x, rfl⟩
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y; obtain ⟨v, rfl⟩ := hqN_surj w
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hπ_ker (c : padicMatrixCokernel A) :
      c ∈ π.ker ↔ ∃ d : padicMatrixCokernel A, (p ^ N) • d = c := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change (zmodMatrixColSpan AN).mkQ (qN v) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_zmodMatrixColSpan_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hqN_surj w
      obtain ⟨u, hu⟩ := exists_nsmul_eq_of_zmodPowVecHom_eq_zero
        (show qN (v - A.mulVec x) = 0 by rw [map_sub, zmodPowVecHom_mulVec, ← hAN, hw, sub_self])
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq _,
        show (p ^ N) • u - v = -(A.mulVec x) by rw [← hu]; abel]
      exact (padicMatrixColSpan A).neg_mem (mem_padicMatrixColSpan_iff.mpr ⟨x, rfl⟩)
    · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ d
      rcases mem_padicMatrixColSpan_iff.mp ((Submodule.Quotient.eq _).mp hd) with ⟨x, hx⟩
      exact ⟨qN (-x), by rw [hAN, ← zmodPowVecHom_mulVec, Matrix.mulVec_neg,
        show v = (p ^ N) • u - A.mulVec x by rw [hx]; abel, map_sub, zmodPowVecHom_nsmul_self,
        zero_sub, map_neg]⟩
  have hπ_step (j : Fin (k + 1)) :
      (padicCokernelFlagStep B j).map π = zmodCokernelFlagStep BN j := by
    ext y; simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_map,
      padicCokernelFlagStep_def, zmodCokernelFlagStep_def]
    refine ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvy⟩ ↦ ?_, fun ⟨w, hw, hwy⟩ ↦ ?_⟩
    · rcases mem_padicMatrixColSpan_iff.mp hv with ⟨x, rfl⟩
      refine ⟨qN ((padicPartialProd B j.rev).mulVec x), ?_, hvy⟩
      rw [zmodPowVecHom_mulVec, ← zmodPartialProd_map_toZModPow, mem_zmodMatrixColSpan_iff]
      exact ⟨qN x, rfl⟩
    · rcases mem_zmodMatrixColSpan_iff.mp hw with ⟨z, rfl⟩; obtain ⟨x, rfl⟩ := hqN_surj z
      refine ⟨(padicMatrixColSpan A).mkQ ((padicPartialProd B j.rev).mulVec x),
        ⟨_, mem_padicMatrixColSpan_iff.mpr ⟨x, rfl⟩, rfl⟩, ?_⟩
      change mkAN (qN ((padicPartialProd B j.rev).mulVec x)) = y
      rw [zmodPowVecHom_mulVec, ← zmodPartialProd_map_toZModPow]; exact hwy
  have hN_split : p ^ N = p * p ^ (N - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩; simp [pow_succ']
  let mkIso (hker : π.ker = ⊥) : padicMatrixCokernel A ≃+ zmodMatrixCokernel AN :=
    AddEquiv.ofBijective π ⟨(AddMonoidHom.ker_eq_bot_iff π).mp hker, hπ_surj⟩
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e', he'⟩ ↦ ?_⟩
  · have hker : π.ker = ⊥ := eq_bot_iff.mpr fun c hc ↦ by
      obtain ⟨d, rfl⟩ := (hπ_ker c).mp hc
      exact e.injective (by
        rw [map_nsmul, hN_split, mul_nsmul', hexp (e d), nsmul_zero, map_zero])
    exact ⟨(mkIso hker).symm.trans e, fun j ↦ by
      rw [addSubgroup_map_trans, ← hπ_step j,
        show π = (mkIso hker).toAddMonoidHom from rfl, addSubgroup_map_symm, he j]⟩
  · let Msub : Submodule ℤ_[p] (padicMatrixCokernel A) :=
      LinearMap.range (LinearMap.lsmul ℤ_[p] (padicMatrixCokernel A) ((p : ℤ_[p]) ^ (N - 1)))
    have hle_smul : Msub ≤ Ideal.span {(p : ℤ_[p])} • Msub := fun _ ⟨y, hy⟩ ↦ by
      have hmem_ker : ((p ^ (N - 1)) • y) ∈ π.ker := e'.injective (by
        change e' (π ((p ^ (N - 1)) • y)) = e' 0; rw [map_nsmul, map_nsmul, hexp, map_zero])
      obtain ⟨d, hd⟩ := (hπ_ker _).mp hmem_ker
      rw [← hy, show (LinearMap.lsmul ℤ_[p] _ ((p : ℤ_[p]) ^ (N - 1))) y =
          (p : ℤ_[p]) • (((p : ℤ_[p]) ^ (N - 1)) • d) by
        change ((p : ℤ_[p]) ^ (N - 1)) • y = _
        simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← mul_nsmul', ← hN_split, hd]]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) ⟨d, rfl⟩
    have hjac : Ideal.span {(p : ℤ_[p])} ≤ Ring.jacobson ℤ_[p] := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_padicInt_iff_toZMod_ne_zero]
      push Not; exact (PadicInt.toZMod_eq_zero_iff_dvd (p : ℤ_[p])).mpr dvd_rfl
    have hMsub_bot := Submodule.eq_bot_of_le_smul_of_le_jacobson _ Msub
      (IsNoetherian.noetherian Msub) hle_smul hjac
    have hker : π.ker = ⊥ := eq_bot_iff.mpr fun c hc ↦ by
      obtain ⟨d, rfl⟩ := (hπ_ker c).mp hc
      have hd0 : (p ^ (N - 1)) • d = 0 := by
        have hmem : ((p : ℤ_[p]) ^ (N - 1)) • d ∈ Msub := ⟨d, rfl⟩
        rwa [hMsub_bot, Submodule.mem_bot, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hmem
      rw [hN_split, mul_nsmul', hd0, nsmul_zero]; exact AddSubgroup.zero_mem ⊥
    exact ⟨(mkIso hker).trans e', fun j ↦ by
      rw [addSubgroup_map_trans, show (mkIso hker).toAddMonoidHom = π from rfl, hπ_step j, he' j]⟩

private lemma measurableSet_matZ_singleton {a n : ℕ} (A : MatZ a n) :
    MeasurableSet ({A} : Set (MatZ a n)) :=
  (show ({A} : Set (MatZ a n)) = (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (ZMod a)).symm ⁻¹'
      (Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ {A i j}) by ext B; simp [Matrix.ext_iff]) ▸
    (Matrix.ofMeasurableEquiv (Fin n) (Fin n) (ZMod a)).symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ .singleton _)

private lemma measurableSet_matZ {a n : ℕ} [NeZero a] (S : Set (MatZ a n)) :
    MeasurableSet S := by
  rw [← Set.biUnion_of_singleton S]
  exact MeasurableSet.biUnion S.to_countable fun A _ ↦ measurableSet_matZ_singleton A

private lemma measurableSet_pi_matZ {a k n : ℕ} [NeZero a] (S : Set (Fin k → MatZ a n)) :
    MeasurableSet S := by
  rw [← Set.biUnion_of_singleton S]
  refine MeasurableSet.biUnion S.to_countable fun M _ ↦ ?_
  rw [show ({M} : Set (Fin k → MatZ a n)) = Set.univ.pi fun i ↦ {M i} by ext; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_matZ_singleton (M i)

/-- **Mod-$p^N$ uniform matrix probability identity**: if $1 \le N$ and $p^{N-1} G = 0$, the
`padicMatrixHaarProb` probability of `CokernelFlagIsoEvent B G H` equals the uniform probability
over $M_n(\mathbb{Z}/p^N\mathbb{Z})^k$ of `ModCokernelFlagIsoEvent M G H`. -/
theorem pi_padicMatrixHaarProb_real_cokernelFlagIsoEvent_eq_uniform (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {k n N : ℕ} (hN : 1 ≤ N)
    (G : Type*) [AddCommGroup G] (hexp : ∀ g : G, (p ^ (N - 1)) • g = 0)
    (H : Fin (k + 1) → AddSubgroup G) :
    (Measure.pi fun _ : Fin k ↦ padicMatrixHaarProb p n).real
        {B | CokernelFlagIsoEvent B G H} =
      (uniformOn (Set.univ : Set (Fin k → Matrix (Fin n) (Fin n) (ZMod (p ^ N))))).real
        {M | ModCokernelFlagIsoEvent M G H} := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
  let SM : Set (Fin k → MatZ (p ^ N) n) := {M | ModCokernelFlagIsoEvent M G H}
  rw [show {B : Fin k → MatP p n | CokernelFlagIsoEvent B G H} =
      (fun B i ↦ redMat N (B i)) ⁻¹' SM from
      Set.ext fun B ↦ cokernelFlagIsoEvent_iff_modCokernelFlagIsoEvent hN B G hexp H,
    Measure.real_def, Measure.real_def, ← Measure.map_apply
      (measurable_pi_matrix_map_toZModPow p k n N) (measurableSet_pi_matZ SM),
    map_toZModPow_pi_padicMatrixHaarProb]

end ModReduction

/-! ### 4. Exact finite-$n$ cokernel flag distribution and Cohen--Lenstra flag limit -/

section FlagFormula

private lemma finite_surjective_free_hom {n : ℕ} (A : Type*) [AddCommGroup A] [Finite A] :
    Finite (SurjFree n A) := by
  refine Finite.of_injective (fun φ (i : Fin n) ↦ φ.1 (Pi.single i 1)) fun φ₁ φ₂ h ↦
    Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)
  have hsum (φ : SurjFree n A) : φ.1 x = ∑ i : Fin n, x i • φ.1 (Pi.single i 1) := by
    conv_lhs => rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℤ) from
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_zsmul φ.1 (x i) (Pi.single i 1)
  rw [hsum φ₁, hsum φ₂]; exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) (congr_fun h i)

private lemma card_surjFree_ne_zero {n : ℕ} (A : Type*) [AddCommGroup A] [Finite A]
    (hA : Nonempty (SurjFree n A)) : (Nat.card (SurjFree n A) : ℝ) ≠ 0 := by
  have := finite_surjective_free_hom (n := n) A; let _ := Fintype.ofFinite (SurjFree n A)
  exact Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨hA, inferInstance⟩).ne'

private def PadicLatticeFlag (p k n : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G]
    (H : Fin (k + 1) → AddSubgroup G) : Type _ :=
  {L : Fin (k + 1) → Submodule ℤ_[p] (VecP p n) // L 0 = ⊤ ∧ Antitone L ∧
    ∃ e : (VecP p n ⧸ L (Fin.last k)) ≃+ G, ∀ j : Fin (k + 1),
      ((L j.rev).map (L (Fin.last k)).mkQ).toAddSubgroup.map e.toAddMonoidHom = H j}

private lemma padicLatticeFlag_card {p k n : ℕ} [Fact p.Prime] (G : Type*) [AddCommGroup G]
    [Finite G] (hG : IsAddPGroup p G) {H : Fin (k + 1) → AddSubgroup G} (hmono : Monotone H)
    (h0 : H 0 = ⊥) (hlast : H (Fin.last k) = ⊤) :
    Finite (PadicLatticeFlag p k n G H) ∧ Nat.card (PadicLatticeFlag p k n G H) *
      Nat.card (FlagAut G H) = Nat.card (SurjFree n G) := by
  have hp : p.Prime := Fact.out; obtain ⟨N, hGN⟩ := hG.exists_card_eq
  have hpowN_G (g : G) : (p ^ N) • g = 0 := by rw [← hGN]; exact card_nsmul_eq_zero'
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  let qN := zmodPowVecHom p n N; have hqN_surj := surjective_zmodPowVecHom p n N
  let rN : (Fin n → ℤ) →+ (Fin n → ZMod (p ^ N)) :=
    AddMonoidHom.mk' (fun x i ↦ (x i : ZMod (p ^ N))) fun _ _ ↦ by funext i; simp
  have hrN_surj : Function.Surjective rN :=
    fun w ↦ ⟨fun i ↦ ((w i).val : ℤ), funext fun i ↦ by simp [rN]⟩
  let ι : (Fin n → ℤ) →+ VecP p n :=
    AddMonoidHom.mk' (fun x i ↦ (x i : ℤ_[p])) fun _ _ ↦ by funext i; simp
  have hqN_ι (x : Fin n → ℤ) : qN (ι x) = rN x :=
    funext fun i ↦ by change PadicInt.toZModPow N ((x i : ℤ) : ℤ_[p]) = _; simp [rN]
  have hLiftInt (ψ : (Fin n → ℤ) →+ G) : rN.ker ≤ ψ.ker := fun x hx ↦ by
    choose y hy using fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (p ^ N)).mp (congr_fun hx i)
    change ψ x = 0; rw [show x = (p ^ N) • y from funext fun i ↦ by
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]; exact hy i, map_nsmul, hpowN_G]
  have hpowN_ker (L : Submodule ℤ_[p] (VecP p n)) (he : Nonempty ((VecP p n ⧸ L) ≃+ G)) :
      qN.ker ≤ L.toAddSubgroup := fun v hv ↦ by
    obtain ⟨e⟩ := he; obtain ⟨u, rfl⟩ := exists_nsmul_eq_of_zmodPowVecHom_eq_zero hv
    exact (Submodule.Quotient.mk_eq_zero L).mp (e.injective (by
      change e (L.mkQ ((p ^ N) • u)) = e 0; rw [map_nsmul, map_nsmul, hpowN_G, map_zero]))
  let refIso (F : PadicLatticeFlag p k n G H) : {e : (VecP p n ⧸ F.1 (Fin.last k)) ≃+ G //
      ∀ j, ((F.1 j.rev).map (F.1 (Fin.last k)).mkQ).toAddSubgroup.map e.toAddMonoidHom = H j} :=
    ⟨F.2.2.2.choose, F.2.2.2.choose_spec⟩
  let fwd : PadicLatticeFlag p k n G H × FlagAut G H → SurjFree n G := fun ⟨F, α⟩ ↦
    ⟨(α.1.toAddMonoidHom.comp ((refIso F).1.toAddMonoidHom.comp
        (F.1 (Fin.last k)).mkQ.toAddMonoidHom)).comp ι,
      α.1.surjective.comp ((refIso F).1.surjective.comp fun c ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c; obtain ⟨x, hx⟩ := hrN_surj (qN v)
        refine ⟨x, ?_⟩; change (F.1 (Fin.last k)).mkQ (ι x) = (F.1 (Fin.last k)).mkQ v
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hpowN_ker _ ⟨(refIso F).1⟩ (by
          change qN (ι x - v) = 0; rw [map_sub, hqN_ι, hx, sub_self]))⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨F₁, α₁⟩ ⟨F₂, α₂⟩ h
    have hfun (x : Fin n → ℤ) : α₁.1 ((refIso F₁).1 ((F₁.1 (Fin.last k)).mkQ (ι x))) =
        α₂.1 ((refIso F₂).1 ((F₂.1 (Fin.last k)).mkQ (ι x))) :=
      congr_fun (congr_arg (fun s : SurjFree n G ↦ ⇑s.1) h) x
    have hfun_p (v : VecP p n) : α₁.1 ((refIso F₁).1 ((F₁.1 (Fin.last k)).mkQ v)) =
        α₂.1 ((refIso F₂).1 ((F₂.1 (Fin.last k)).mkQ v)) := by
      obtain ⟨x, hx⟩ := hrN_surj (qN v)
      have hmk (F : PadicLatticeFlag p k n G H) :
          (F.1 (Fin.last k)).mkQ v = (F.1 (Fin.last k)).mkQ (ι x) := by
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hpowN_ker _ ⟨(refIso F).1⟩ (by
          change qN (v - ι x) = 0; rw [map_sub, hqN_ι, hx, sub_self])
      rw [hmk F₁, hmk F₂, hfun x]
    have hF_eq : F₁ = F₂ := by
      have hmem (F : PadicLatticeFlag p k n G H) (α : FlagAut G H) (v : VecP p n) (j : Fin _) :
          v ∈ F.1 j ↔ α.1 ((refIso F).1 ((F.1 (Fin.last k)).mkQ v)) ∈ H j.rev := by
        have hc := Submodule.comap_map_mkQ (F.1 (Fin.last k)) (F.1 j)
        rw [sup_eq_right.mpr (F.2.2.1 (Fin.le_last j))] at hc
        rw [← hc, Submodule.mem_comap, ← Submodule.mem_toAddSubgroup, show
          ((F.1 j).map (F.1 (Fin.last k)).mkQ).toAddSubgroup =
            ((F.1 j.rev.rev).map (F.1 (Fin.last k)).mkQ).toAddSubgroup by rw [Fin.rev_rev],
          ← α.2 j.rev, ← (refIso F).2 j.rev, AddSubgroup.map_map]
        exact ⟨fun hx ↦ ⟨_, hx, rfl⟩,
          fun ⟨_, hy, hyx⟩ ↦ ((refIso F).1.trans α.1).injective hyx ▸ hy⟩
      exact Subtype.ext (funext fun j ↦ Submodule.ext fun v ↦ by
        rw [hmem F₁ α₁ v j, hmem F₂ α₂ v j, hfun_p v])
    subst hF_eq; refine Prod.ext rfl (Subtype.ext (AddEquiv.ext fun g ↦ ?_))
    obtain ⟨v, rfl⟩ := (refIso F₁).1.surjective g
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v; exact hfun_p u
  have hsurj : Function.Surjective fwd := fun φ ↦ by
    let ψ : (Fin n → ZMod (p ^ N)) →+ G := (QuotientAddGroup.lift rN.ker φ.1 (hLiftInt φ.1)).comp
      (QuotientAddGroup.quotientKerEquivOfSurjective rN hrN_surj).symm.toAddMonoidHom
    have hψ_comp (x : Fin n → ℤ) : ψ (rN x) = φ.1 x := by
      have heq : (QuotientAddGroup.quotientKerEquivOfSurjective rN hrN_surj).symm (rN x) =
          QuotientAddGroup.mk x := (QuotientAddGroup.quotientKerEquivOfSurjective rN
            hrN_surj).injective (by rw [AddEquiv.apply_symm_apply]; rfl)
      dsimp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]; rw [heq]; rfl
    have hψ_surj : Function.Surjective ψ := fun g ↦ let ⟨x, hx⟩ := φ.2 g; ⟨rN x, hx ▸ hψ_comp x⟩
    let θ : VecP p n →+ G := ψ.comp qN; have hθ_surj := hψ_surj.comp hqN_surj
    let L_of (S : AddSubgroup G) : Submodule ℤ_[p] (VecP p n) :=
      { toAddSubmonoid := (S.comap θ).toAddSubmonoid
        smul_mem' := fun r v hv ↦ by
          let z : ℤ := ((PadicInt.toZModPow N r).val : ℤ)
          have hq : qN (r • v) = z • qN v := funext fun i ↦ by
            change PadicInt.toZModPow N (r * v i) = z • PadicInt.toZModPow N (v i)
            rw [map_mul, show PadicInt.toZModPow N r = (z : ZMod (p ^ N)) by simp [z],
              zsmul_eq_mul]
          change ψ (qN (r • v)) ∈ S; rw [hq, map_zsmul]; exact S.zsmul_mem hv z }
    let L : Fin (k + 1) → Submodule ℤ_[p] (VecP p n) := fun j ↦ L_of (H j.rev)
    let eθ : (VecP p n ⧸ L (Fin.last k)) ≃+ G :=
      (QuotientAddGroup.quotientAddEquivOfEq (by ext v; simp [L, Fin.rev_last, h0, L_of])).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective θ hθ_surj)
    have hFlag (j : Fin (k + 1)) :
        ((L j.rev).map (L (Fin.last k)).mkQ).toAddSubgroup.map eθ.toAddMonoidHom = H j := by
      have heθ_mk (v : VecP p n) : eθ ((L (Fin.last k)).mkQ v) = θ v := rfl
      have hmemL (v : VecP p n) : v ∈ L j.rev ↔ θ v ∈ H j := by
        change θ v ∈ H j.rev.rev ↔ θ v ∈ H j; rw [Fin.rev_rev]
      ext g; simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_map,
        AddEquiv.coe_toAddMonoidHom]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ⟨v, hv, ha⟩, hag⟩; rw [← hag, ← ha, heθ_mk]; exact (hmemL v).mp hv
      · intro hg; obtain ⟨v, hvg⟩ := hθ_surj g; exact ⟨(L (Fin.last k)).mkQ v,
          ⟨v, (hmemL v).mpr (by change θ v = g at hvg; rwa [hvg]), rfl⟩,
          by change θ v = g at hvg; rw [heθ_mk, hvg]⟩
    let F : PadicLatticeFlag p k n G H := ⟨L, by ext v; simp [L, hlast, L_of],
      fun _ _ hij _ hv ↦ hmono (Fin.rev_le_rev.mpr hij) hv, ⟨eθ, hFlag⟩⟩
    let α : FlagAut G H := ⟨(refIso F).1.symm.trans eθ, fun j ↦ by
      rw [addSubgroup_map_trans]; nth_rw 1 [← (refIso F).2 j]; rw [addSubgroup_map_symm, hFlag j]⟩
    refine ⟨(F, α), Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)⟩
    change α.1 ((refIso F).1 ((F.1 (Fin.last k)).mkQ (ι x))) = φ.1 x
    rw [show α.1 ((refIso F).1 ((F.1 (Fin.last k)).mkQ (ι x))) =
      eθ ((F.1 (Fin.last k)).mkQ (ι x)) by simp [α]]
    change ψ (qN (ι x)) = φ.1 x; rw [hqN_ι, hψ_comp]
  let e := Equiv.ofBijective fwd ⟨hfwd_inj, hsurj⟩; have := finite_surjective_free_hom (n := n) G
  have : Finite (PadicLatticeFlag p k n G H × FlagAut G H) :=
    Finite.of_equiv (SurjFree n G) e.symm
  exact ⟨Finite.of_injective (fun F ↦ (F, (⟨AddEquiv.refl G, fun _ ↦ by simp⟩ : FlagAut G H)))
    fun _ _ h ↦ (Prod.ext_iff.mp h).1, by rw [← Nat.card_prod, Nat.card_congr e]⟩

private lemma injective_of_padicMatrixColSpan_index_eq_pow {p n m : ℕ} [Fact p.Prime]
    {P : MatP p n} {L : Submodule ℤ_[p] (VecP p n)} (hL : L.toAddSubgroup.index = p ^ m)
    (hP : padicMatrixColSpan P = L) : Function.Injective (Matrix.mulVecLin P) := by
  obtain ⟨E, _, hE_inj, _, _, _, hspan_iff⟩ := exists_basis_matrix_of_index_eq_pow hL
  obtain ⟨C, rfl, hC⟩ := (hspan_iff P).mp hP
  have hunit := isUnit_det_of_padicMatrixColSpan_eq_top
    ((padicMatrixColSpan_eq_top_iff_isUnit_toZMod_det C).mpr hC)
  rw [Matrix.mulVecLin_mul]; refine hE_inj.comp fun x y hxy ↦ sub_eq_zero.mp ?_
  have hinv : C⁻¹.mulVec (C.mulVec (x - y)) = 0 := by
    rw [show C.mulVec (x - y) = Matrix.mulVecLin C (x - y) from rfl, map_sub, hxy, sub_self,
      Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hunit, Matrix.one_mulVec] at hinv

private lemma measurable_padicPartialProd {p k n : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (j : Fin (k + 1)) :
    Measurable (fun M : Fin k → MatP p n ↦ padicPartialProd M j) := by
  induction j using Fin.induction with
  | zero => simp_rw [padicPartialProd_zero]; exact measurable_const
  | succ i hi =>
    simp_rw [padicPartialProd_succ]; rw [Matrix.measurable_iff]; intro r s
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun c _ ↦
      (Matrix.measurable_apply.comp hi).mul (Matrix.measurable_apply.comp (measurable_pi_apply i))

private lemma chain_haar_prob {p n : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : ∀ (k' : ℕ) (L : Fin (k' + 1) → Submodule ℤ_[p] (VecP p n))
      (_ : L 0 = ⊤) (_ : Antitone L) (m : ℕ) (_ : (L (Fin.last k')).toAddSubgroup.index = p ^ m),
      MeasurableSet {M : Fin k' → MatP p n | ∀ j : Fin (k' + 1),
        padicMatrixColSpan (padicPartialProd M j) = L j} ∧
      (piHaar p k' n).real {M | ∀ j : Fin (k' + 1),
        padicMatrixColSpan (padicPartialProd M j) = L j} =
        ((p : ℝ) ^ m)⁻¹ ^ n * (etaProd p n) ^ k' := by
  have hp : p.Prime := Fact.out; intro k'; induction k' with
  | zero =>
    intro L hL0 _ m hm
    have hset : {M : Fin 0 → MatP p n |
        ∀ j : Fin 1, padicMatrixColSpan (padicPartialProd M j) = L j} = Set.univ := by
      ext M; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j; fin_cases j; simpa [padicPartialProd_zero] using hL0.symm
    obtain rfl : m = 0 := Nat.pow_right_injective hp.two_le (by
      dsimp only; rw [← hm, show L (Fin.last 0) = ⊤ from hL0, Submodule.top_toAddSubgroup,
        AddSubgroup.index_top, pow_zero])
    rw [hset]; exact ⟨MeasurableSet.univ, by simp [Measure.real_def]⟩
  | succ k' ih =>
    intro L hL0 hLanti m hm
    let L_init : Fin (k' + 1) → Submodule ℤ_[p] (VecP p n) := fun j ↦ L j.castSucc
    have hle_last :
        (L (Fin.last (k' + 1))).toAddSubgroup ≤ (L_init (Fin.last k')).toAddSubgroup :=
      hLanti (Fin.le_last _)
    obtain ⟨m_init, _, hm_init⟩ :=
      (Nat.dvd_prime_pow hp).mp (hm ▸ AddSubgroup.index_dvd_of_le hle_last)
    obtain ⟨m_rel, _, hm_rel⟩ :=
      (Nat.dvd_prime_pow hp).mp (hm ▸ AddSubgroup.relIndex_dvd_index_of_le hle_last)
    have hm_add : m_rel + m_init = m := Nat.pow_right_injective hp.two_le (by
      have h := AddSubgroup.relIndex_mul_index hle_last
      rwa [hm_rel, hm_init, hm, ← pow_add] at h)
    obtain ⟨hinit_meas, hinit_prob⟩ :=
      ih L_init hL0 (fun a b hab ↦ hLanti (Fin.castSucc_le_castSucc_iff.mpr hab)) m_init hm_init
    have hfib_eq (P : MatP p n) (hP : padicMatrixColSpan P = L_init (Fin.last k')) :
        {B : MatP p n | padicMatrixColSpan (P * B) = L (Fin.last (k' + 1))} =
          {B | padicMatrixColSpan B =
            (L (Fin.last (k' + 1))).comap (Matrix.mulVecLin P)} ∧
        ((L (Fin.last (k' + 1))).comap (Matrix.mulVecLin P)).toAddSubgroup.index = p ^ m_rel := by
      have hP_inj := injective_of_padicMatrixColSpan_index_eq_pow hm_init hP; refine ⟨?_, ?_⟩
      · ext B; simp only [Set.mem_ofPred_eq, padicMatrixColSpan_mul]
        refine ⟨fun hB ↦ by rw [← hB, Submodule.comap_map_eq_of_injective hP_inj], fun hB ↦ ?_⟩
        rw [hB, Submodule.map_comap_eq]; exact inf_of_le_right (by
          change L (Fin.last (k' + 1)) ≤ LinearMap.range (Matrix.mulVecLin P)
          rw [← padicMatrixColSpan_def, hP]; exact hLanti (Fin.le_last _))
      · let f : VecP p n →+ (L_init (Fin.last k')).toAddSubgroup := AddMonoidHom.mk'
          (fun x ↦ ⟨P.mulVec x, by
            change P.mulVec x ∈ L_init _; rw [← hP, mem_padicMatrixColSpan_iff]; exact ⟨x, rfl⟩⟩)
          fun x y ↦ Subtype.ext (Matrix.mulVec_add P x y)
        let eP := AddEquiv.ofBijective f ⟨fun _ _ hxy ↦ hP_inj (congr_arg Subtype.val hxy),
          fun ⟨_, hv⟩ ↦ let ⟨x, hx⟩ := mem_padicMatrixColSpan_iff.mp (by rwa [hP])
            ⟨x, Subtype.ext hx⟩⟩
        rw [← show ((L (Fin.last (k' + 1))).toAddSubgroup.addSubgroupOf
            (L_init (Fin.last k')).toAddSubgroup).comap eP.toAddMonoidHom =
            ((L (Fin.last (k' + 1))).comap (Matrix.mulVecLin P)).toAddSubgroup from rfl,
          AddSubgroup.index_comap_of_surjective _ (f := eP.toAddMonoidHom) eP.surjective]
        exact hm_rel
    have hmeas_colSpan :
        MeasurableSet {B : MatP p n | padicMatrixColSpan B = L (Fin.last (k' + 1))} := by
      have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
      obtain ⟨S_M, hpre, _⟩ := exists_modPow_set_colSpan_eq hm
      exact hpre ▸
        (measurableSet_matZ S_M).preimage (measurable_matrix_map_toZModPow p n (m + 1))
    let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ MatP p n) (Fin.last k')
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k' + 1) ↦ padicMatrixHaarProb p n) (Fin.last k')
    let S_full : Set (Fin (k' + 1) → MatP p n) :=
      {M | ∀ j, padicMatrixColSpan (padicPartialProd M j) = L j}
    let S_init : Set (Fin k' → MatP p n) :=
      {M_init | ∀ j, padicMatrixColSpan (padicPartialProd M_init j) = L_init j}
    let S_prod := eSplit.symm ⁻¹' S_full
    have hS_split (B : MatP p n) (M_init : Fin k' → MatP p n) : (B, M_init) ∈ S_prod ↔
        M_init ∈ S_init ∧
          padicMatrixColSpan (padicPartialProd M_init (Fin.last k') * B) =
            L (Fin.last (k' + 1)) := by
      rw [Set.mem_preimage]; let M : Fin (k' + 1) → MatP p n := eSplit.symm (B, M_init)
      have hM_last : M (Fin.last k') = B :=
        congrArg Prod.fst (eSplit.apply_symm_apply (B, M_init))
      have hM_init (t : Fin k') : M t.castSucc = M_init t := by
        change Fin.insertNth (α := fun _ ↦ MatP p n) (Fin.last k') B M_init t.castSucc = M_init t
        rw [← Fin.succAbove_last_apply t]; exact Fin.insertNth_apply_succAbove _ _ _ _
      have hprod_init (j : Fin (k' + 1)) :
          padicPartialProd M j.castSucc = padicPartialProd M_init j := by
        simp only [padicPartialProd_def, Fin.val_castSucc]
        exact congrArg List.prod (List.ext_getElem (by simp) fun r hr₁ _ ↦ by
          simp only [List.getElem_ofFn]; exact hM_init ⟨r, by simp at hr₁; have := j.isLt; omega⟩)
      have hprod_last :
          padicPartialProd M (Fin.last (k' + 1)) = padicPartialProd M_init (Fin.last k') * B := by
        rw [show Fin.last (k' + 1) = (Fin.last k').succ from rfl, padicPartialProd_succ, hM_last,
          hprod_init (Fin.last k')]
      change (∀ j, padicMatrixColSpan (padicPartialProd M j) = L j) ↔ _
      exact ⟨fun hM ↦ ⟨fun j ↦ (congrArg padicMatrixColSpan (hprod_init j)).symm.trans
            (hM j.castSucc),
          (congrArg padicMatrixColSpan hprod_last).symm.trans (hM (Fin.last (k' + 1)))⟩,
        fun ⟨hM_init_mem, hlast⟩ j ↦ Fin.lastCases (hprod_last ▸ hlast)
          (fun i ↦ (congrArg padicMatrixColSpan (hprod_init i)).trans (hM_init_mem i)) j⟩
    have hmeas_last : Measurable (fun pBM : MatP p n × (Fin k' → MatP p n) ↦
        padicPartialProd pBM.2 (Fin.last k') * pBM.1) := by
      rw [Matrix.measurable_iff]; intro a b; simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun c _ ↦
        (Matrix.measurable_apply.comp ((measurable_padicPartialProd (Fin.last k')).comp
          measurable_snd)).mul (Matrix.measurable_apply.comp measurable_fst)
    have hS_prod_meas : MeasurableSet S_prod := by
      rw [show S_prod = (Prod.snd ⁻¹' S_init) ∩ ((fun pBM : MatP p n × (Fin k' → MatP p n) ↦
          padicPartialProd pBM.2 (Fin.last k') * pBM.1) ⁻¹'
            {A | padicMatrixColSpan A = L (Fin.last (k' + 1))}) by
        ext ⟨B, M_init⟩; simp [hS_split]]
      exact (hinit_meas.preimage measurable_snd).inter (hmeas_colSpan.preimage hmeas_last)
    have hS_full_meas : MeasurableSet S_full :=
      (by ext x; simp [S_prod] : eSplit ⁻¹' S_prod = S_full) ▸
        hS_prod_meas.preimage eSplit.measurable
    let c_tail : ℝ≥0∞ := ENNReal.ofReal (((p : ℝ) ^ m_rel)⁻¹ ^ n * etaProd p n)
    have hc_tail_nonneg : 0 ≤ ((p : ℝ) ^ m_rel)⁻¹ ^ n * etaProd p n :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.one_le_pow (j + 1) p hp.pos
        linarith [inv_le_one_of_one_le₀ hp1])
    have hinner (M_init : Fin k' → MatP p n) :
        padicMatrixHaarProb p n ((fun x ↦ (x, M_init)) ⁻¹' S_prod) =
          S_init.indicator (fun _ ↦ c_tail) M_init := by
      by_cases hM : M_init ∈ S_init
      · simp only [Set.indicator_of_mem hM]
        obtain ⟨hfib', hidx'⟩ :=
          hfib_eq (padicPartialProd M_init (Fin.last k')) (hM (Fin.last k'))
        rw [show (fun x ↦ (x, M_init)) ⁻¹' S_prod =
            {B | padicMatrixColSpan (padicPartialProd M_init (Fin.last k') * B) =
              L (Fin.last (k' + 1))} by ext B; simp [hS_split B M_init, hM], hfib']
        have hprob_real := padicMatrixHaarProb_real_colSpan_eq p hidx'
        rw [Measure.real_def] at hprob_real
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hprob_real]; rfl
      · simp only [Set.indicator_of_notMem hM]
        rw [show (fun x ↦ (x, M_init)) ⁻¹' S_prod = ∅ by ext B; simp [hS_split B M_init, hM],
          measure_empty]
    refine ⟨hS_full_meas, ?_⟩
    rw [Measure.real_def, show (piHaar p (k' + 1) n) S_full =
        ((padicMatrixHaarProb p n).prod (piHaar p k' n)) S_prod by
        rw [← Measure.map_apply eSplit.symm.measurable hS_full_meas, hmp.symm.map_eq],
      Measure.prod_apply_symm hS_prod_meas]
    simp_rw [hinner]
    rw [lintegral_indicator_const hinit_meas c_tail, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_tail_nonneg, ← Measure.real_def, hinit_prob,
      show ((p : ℝ) ^ m)⁻¹ ^ n = ((p : ℝ) ^ m_rel)⁻¹ ^ n * ((p : ℝ) ^ m_init)⁻¹ ^ n by
        rw [← mul_pow, ← mul_inv, ← pow_add, ← hm_add], pow_succ]; ring

private lemma measurableSet_cokernelFlagIsoEvent {p k n : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (H : Fin (k + 1) → AddSubgroup G) (hmono : Monotone H)
    (h0 : H 0 = ⊥) (hlast : H (Fin.last k) = ⊤) :
    MeasurableSet {M : Fin k → MatP p n | CokernelFlagIsoEvent M G H} ∧
      (piHaar p k n).real {M | CokernelFlagIsoEvent M G H} =
        (Nat.card (FlagAut G H) : ℝ)⁻¹ *
          ((Nat.card (SurjFree n G) : ℝ) / ((Nat.card G : ℝ) ^ n)) *
          (∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹)) ^ k := by
  obtain ⟨N, hGN⟩ := hG.exists_card_eq
  obtain ⟨hfin_flag, hcard_flag⟩ := padicLatticeFlag_card G hG hmono h0 hlast
  have : Finite (PadicLatticeFlag p k n G H) := hfin_flag
  let _ := Fintype.ofFinite (PadicLatticeFlag p k n G H)
  let fiber (F : PadicLatticeFlag p k n G H) : Set (Fin k → MatP p n) :=
    {M | ∀ j : Fin (k + 1), padicMatrixColSpan (padicPartialProd M j) = F.1 j}
  have hunion : {M : Fin k → MatP p n | CokernelFlagIsoEvent M G H} =
      ⋃ F : PadicLatticeFlag p k n G H, fiber F := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fiber]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨⟨fun j ↦ padicMatrixColSpan (padicPartialProd M j), by simp,
        padicMatrixColSpan_padicPartialProd_antitone M,
        ⟨e, fun j ↦ by simpa only [← padicCokernelFlagStep_def] using he j⟩⟩, fun _ ↦ rfl⟩,
      fun ⟨F, hF⟩ ↦ ?_⟩
    obtain ⟨e, he⟩ := F.2.2.2
    let eqv := QuotientAddGroup.quotientAddEquivOfEq
      (congrArg Submodule.toAddSubgroup (hF (Fin.last k)))
    refine ⟨eqv.trans e, fun j ↦ ?_⟩
    rw [← he j]; ext g; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom,
      padicCokernelFlagStep_def, Submodule.mem_toAddSubgroup, Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvg⟩ ↦ ⟨(F.1 (Fin.last k)).mkQ v, ⟨v, hF j.rev ▸ hv, rfl⟩, hvg⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hvg⟩ ↦ ⟨(padicMatrixColSpan (padicPartialProd M (Fin.last k))).mkQ v,
        ⟨v, by rw [hF j.rev]; exact hv, rfl⟩, hvg⟩⟩
  have hdisj : Pairwise (fun F₁ F₂ ↦ Disjoint (fiber F₁) (fiber F₂)) := fun F₁ F₂ hne ↦
    Set.disjoint_left.mpr fun M h1 h2 ↦ hne (Subtype.ext (funext fun j ↦
      (h1 j).symm.trans (h2 j)))
  have hfib_prop (F : PadicLatticeFlag p k n G H) : MeasurableSet (fiber F) ∧
      (piHaar p k n).real (fiber F) =
        ((Nat.card G : ℝ)⁻¹ ^ n) * (∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹)) ^ k := by
    obtain ⟨e, _⟩ := F.2.2.2
    obtain ⟨hm, hr⟩ :=
      chain_haar_prob k F.1 F.2.1 F.2.2.1 N ((Nat.card_congr e.toEquiv).trans hGN)
    exact ⟨hm, by simpa [hGN, Nat.cast_pow, etaProd] using hr⟩
  refine ⟨hunion ▸ MeasurableSet.iUnion fun F ↦ (hfib_prop F).1, ?_⟩
  rw [hunion, MeasureTheory.measureReal_iUnion_fintype hdisj fun F ↦ (hfib_prop F).1]
  simp_rw [fun F ↦ (hfib_prop F).2, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have haut_pos : 0 < Nat.card (FlagAut G H) := by
    let _ := Fintype.ofFinite (FlagAut G H)
    exact Nat.card_pos_iff.mpr ⟨⟨⟨AddEquiv.refl G, fun j ↦ by simp⟩⟩, inferInstance⟩
  have hflag_eq : (Nat.card (PadicLatticeFlag p k n G H) : ℝ) =
      (Nat.card (FlagAut G H) : ℝ)⁻¹ * (Nat.card (SurjFree n G) : ℝ) := by
    have hcast : (Nat.card (PadicLatticeFlag p k n G H) : ℝ) * (Nat.card (FlagAut G H) : ℝ) =
        (Nat.card (SurjFree n G) : ℝ) := by exact_mod_cast hcard_flag
    rw [← hcast, mul_comm (Nat.card (PadicLatticeFlag p k n G H) : ℝ),
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr haut_pos.ne')]
  rw [hflag_eq, inv_pow, div_eq_mul_inv]; ring

/-- **Exact finite-$n$ cokernel flag distribution**: for any prime $p$, finite additive abelian
$p$-group $G$, and ascending chain $0 = H_0 \le H_1 \le \cdots \le H_k = G$, the Haar probability
that the partial-product cokernel flag of $k$ independent matrices in $M_n(\mathbb{Z}_p)$ is
isomorphic to $(G, H_\bullet)$ equals
$$|\mathrm{Aut}(G, H_\bullet)|^{-1} \frac{|\mathrm{Surj}(\mathbb{Z}^n, G)|}{|G|^n}
  \prod_{j=1}^n (1 - p^{-j})^k.$$ -/
theorem pi_padicMatrixHaarProb_real_cokernelFlagIsoEvent (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {k n : ℕ}
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    (H : Fin (k + 1) → AddSubgroup G) (hmono : Monotone H)
    (h0 : H 0 = ⊥) (hlast : H (Fin.last k) = ⊤) :
    (Measure.pi fun _ : Fin k ↦ padicMatrixHaarProb p n).real
        {M | CokernelFlagIsoEvent M G H} =
      (Nat.card {α : G ≃+ G // ∀ j, (H j).map α.toAddMonoidHom = H j} : ℝ)⁻¹ *
        ((Nat.card {φ : (Fin n → ℤ) →+ G // Function.Surjective φ} : ℝ) /
          ((Nat.card G : ℝ) ^ n)) *
        (∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹)) ^ k := by
  exact (measurableSet_cokernelFlagIsoEvent G hG H hmono h0 hlast).2

/-- **Asymptotic flag Cohen--Lenstra theorem** (`Huang 2025`): for any prime $p$, finite abelian
$p$-group $G$, and ascending subgroup chain $0 = H_0 \le H_1 \le \cdots \le H_k = G$, as
$n \to \infty$, the Haar probability that the partial-product cokernel flag of $k$ independent
matrices in $M_n(\mathbb{Z}_p)$ is isomorphic to $(G, H_\bullet)$ converges to
$|\mathrm{Aut}(G, H_\bullet)|^{-1} \eta_\infty(p)^k$. -/
theorem tendsto_pi_padicMatrixHaarProb_real_cokernelFlagIsoEvent (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {k : ℕ}
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    (H : Fin (k + 1) → AddSubgroup G) (hmono : Monotone H)
    (h0 : H 0 = ⊥) (hlast : H (Fin.last k) = ⊤) :
    Tendsto
      (fun n : ℕ ↦
        (Measure.pi fun _ : Fin k ↦ padicMatrixHaarProb p n).real
          {M | CokernelFlagIsoEvent M G H})
      atTop
      (𝓝 ((Nat.card {α : G ≃+ G // ∀ j, (H j).map α.toAddMonoidHom = H j} : ℝ)⁻¹ *
        (cohenLenstraConst p) ^ k)) := by
  have hp : p.Prime := Fact.out
  simp_rw [pi_padicMatrixHaarProb_real_cokernelFlagIsoEvent p G hG H hmono h0 hlast]
  let c : ℝ := (Nat.card {α : G ≃+ G // ∀ j, (H j).map α.toAddMonoidHom = H j} : ℝ)⁻¹
  simpa only [c, mul_one] using ((tendsto_const_nhds (x := c)).mul
    (tendsto_natCard_surjective_hom_div_pow G)).mul
    (((hasProd_cohenLenstraConst hp).tendsto_prod_nat).pow k)

end FlagFormula

/-! ### 5. Single-matrix specialization and two-matrix conditional cokernel formula -/

section TwoMatrix

private lemma measurableSet_and_real_cokernel_equiv (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ) (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) :
    MeasurableSet {A : MatP p n | Nonempty (padicMatrixCokernel A ≃+ G)} ∧
      (padicMatrixHaarProb p n).real {A | Nonempty (padicMatrixCokernel A ≃+ G)} =
        (Nat.card (G ≃+ G) : ℝ)⁻¹ * ((Nat.card (SurjFree n G) : ℝ) / ((Nat.card G : ℝ) ^ n)) *
          ∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹) := by
  let H : Fin 2 → AddSubgroup G := ![⊥, ⊤]
  have hmono : Monotone H := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [H]
  obtain ⟨hmeas1, hflag⟩ := measurableSet_cokernelFlagIsoEvent (n := n) G hG H hmono rfl rfl
  let e1 := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ MatP p n)
  have hmp1 := MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 ↦ padicMatrixHaarProb p n)
  have hprod1 (M : Fin 1 → MatP p n) : padicPartialProd M (Fin.last 1) = M 0 := by
    rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, padicPartialProd_succ,
      show (0 : Fin 1).castSucc = 0 from rfl, padicPartialProd_zero, one_mul]
  have hiff (M : Fin 1 → MatP p n) :
      CokernelFlagIsoEvent M G H ↔ Nonempty (padicMatrixCokernel (M 0) ≃+ G) := by
    let eqv : padicMatrixCokernel (padicPartialProd M (Fin.last 1)) ≃+
        padicMatrixCokernel (M 0) :=
      QuotientAddGroup.quotientAddEquivOfEq
        (congrArg (padicMatrixColSpan · |>.toAddSubgroup) (hprod1 M))
    refine ⟨fun ⟨e, _⟩ ↦ ⟨eqv.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eqv.trans e, fun j ↦ ?_⟩⟩
    fin_cases j
    · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, padicCokernelFlagStep_zero]; simp [H]
    · rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, padicCokernelFlagStep_last]
      exact addSubgroup_map_top _
  have hsetA : {A : MatP p n | Nonempty (padicMatrixCokernel A ≃+ G)} =
      e1.symm ⁻¹' {M | CokernelFlagIsoEvent M G H} := by
    ext A; have h := (hiff (e1.symm A)).symm
    rw [show e1.symm A 0 = A from e1.apply_symm_apply A] at h; exact h
  have hmeasA : MeasurableSet {A : MatP p n | Nonempty (padicMatrixCokernel A ≃+ G)} :=
    hsetA ▸ hmeas1.preimage e1.symm.measurable
  refine ⟨hmeasA, ?_⟩
  rw [show (padicMatrixHaarProb p n).real {A | Nonempty (padicMatrixCokernel A ≃+ G)} =
      (piHaar p 1 n).real {M | CokernelFlagIsoEvent M G H} by
      rw [show {M | CokernelFlagIsoEvent M G H} =
          e1 ⁻¹' {A | Nonempty (padicMatrixCokernel A ≃+ G)} from Set.ext hiff,
        Measure.real_def, Measure.real_def, ← Measure.map_apply e1.measurable hmeasA,
        hmp1.map_eq], hflag, Nat.card_congr (⟨Subtype.val, fun α ↦ ⟨α, fun j ↦ by
          fin_cases j <;> simp [H]⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩ :
          FlagAut G H ≃ (G ≃+ G)), pow_one]

/-- **Friedman--Washington single-matrix cokernel distribution**: for any finite abelian
$p$-group $G$, the Haar probability that a random $n \times n$ matrix over $\mathbb{Z}_p$ has
cokernel isomorphic to $G$ equals
$$|\mathrm{Aut}(G)|^{-1} \frac{|\mathrm{Surj}(\mathbb{Z}^n, G)|}{|G|^n}
  \prod_{j=1}^n (1 - p^{-j}).$$ -/
theorem padicMatrixHaarProb_real_cokernel_equiv (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ)
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    (padicMatrixHaarProb p n).real {A | Nonempty (padicMatrixCokernel A ≃+ G)} =
      (Nat.card (G ≃+ G) : ℝ)⁻¹ *
        ((Nat.card {φ : (Fin n → ℤ) →+ G // Function.Surjective φ} : ℝ) /
          ((Nat.card G : ℝ) ^ n)) *
        ∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹) := by
  exact (measurableSet_and_real_cokernel_equiv p n G hG).2

/-- The Hall subgroup count $N(G; H, K)$: the number of subgroups $N \le G$ such that
$N \simeq_+ H$ and $G / N \simeq_+ K$. -/
noncomputable def hallSubgroupCount (G H K : Type*)
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] : ℕ :=
  Nat.card {N : AddSubgroup G // Nonempty (N ≃+ H) ∧ Nonempty ((G ⧸ N) ≃+ K)}

/-- Definitional unfolding of `hallSubgroupCount`. -/
theorem hallSubgroupCount_def (G H K : Type*)
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] :
    hallSubgroupCount G H K =
      Nat.card {N : AddSubgroup G // Nonempty (N ≃+ H) ∧ Nonempty ((G ⧸ N) ≃+ K)} := by rfl

private lemma cokernel_two_flag_iff {p n : ℕ} [Fact p.Prime] (M : Fin 2 → MatP p n)
    {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [Finite K] :
    (Nonempty (padicMatrixCokernel (M 0 * M 1) ≃+ G) ∧
        Nonempty (padicMatrixCokernel (M 0) ≃+ K) ∧
        Nonempty (padicMatrixCokernel (M 1) ≃+ H)) ↔
      ∃ N : {N : AddSubgroup G // Nonempty (N ≃+ H) ∧ Nonempty ((G ⧸ N) ≃+ K)},
        CokernelFlagIsoEvent M G ![⊥, N.1, ⊤] := by
  let L0 := padicMatrixColSpan (M 0); let L1 := padicMatrixColSpan (M 1)
  let L01 := padicMatrixColSpan (M 0 * M 1)
  have hprod2 : padicPartialProd M (Fin.last 2) = M 0 * M 1 := by
    rw [show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl, padicPartialProd_succ,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, padicPartialProd_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, padicPartialProd_zero, one_mul]
  have hprod1 : padicPartialProd M (Fin.rev 1) = M 0 := by
    rw [show (Fin.rev (1 : Fin 3)) = (0 : Fin 2).succ from rfl, padicPartialProd_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, padicPartialProd_zero, one_mul]
  let eqvProd : padicMatrixCokernel (M 0 * M 1) ≃+
      padicMatrixCokernel (padicPartialProd M (Fin.last 2)) :=
    QuotientAddGroup.quotientAddEquivOfEq
      (congrArg (padicMatrixColSpan · |>.toAddSubgroup) hprod2.symm)
  have hstep1_map :
      (L0.map L01.mkQ).toAddSubgroup.map eqvProd.toAddMonoidHom = padicCokernelFlagStep M 1 := by
    ext x; simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_map,
      padicCokernelFlagStep_def, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvx⟩ ↦ ⟨v, by change v ∈ padicMatrixColSpan _; rwa [hprod1], hvx⟩,
      fun ⟨v, hv, hvx⟩ ↦ ⟨L01.mkQ v, ⟨v, by change v ∈ padicMatrixColSpan _; rwa [← hprod1], rfl⟩,
        hvx⟩⟩
  have hCprod_quot : (VecP p n ⧸ L0) ≃+
      (padicMatrixCokernel (padicPartialProd M (Fin.last 2)) ⧸ padicCokernelFlagStep M 1) :=
    (QuotientAddGroup.quotientQuotientEquivQuotient L01.toAddSubgroup L0.toAddSubgroup
      (padicMatrixColSpan_mul_le (M 0) (M 1))).symm.trans
      (QuotientAddGroup.congr _ _ eqvProd hstep1_map)
  have hstep1_equiv_cok1 (heK : Nonempty (padicMatrixCokernel (M 0) ≃+ K)) :
      Nonempty (padicCokernelFlagStep M 1 ≃+ padicMatrixCokernel (M 1)) := by
    obtain ⟨eK⟩ := heK
    let eL := (Submodule.smithNormalFormBotBasis (Pi.basisFun ℤ_[p] (Fin n))
      (finrank_submodule_padicInt_eq_of_index_pos Nat.card_pos
        (Nat.card_congr eK.toEquiv))).equivFun
    have hM0_inj : Function.Injective (Matrix.mulVecLin (M 0)) := fun x y hxy ↦
      IsNoetherian.injective_of_surjective_endomorphism (eL.toLinearMap.comp
        (LinearMap.codRestrict L0 (Matrix.mulVecLin (M 0)) fun x ↦
          mem_padicMatrixColSpan_iff.mpr ⟨x, rfl⟩)) (eL.surjective.comp fun ⟨_, hv⟩ ↦
        let ⟨x, hx⟩ := mem_padicMatrixColSpan_iff.mp hv; ⟨x, Subtype.ext hx⟩)
        (congrArg eL (Subtype.ext hxy))
    let φ : VecP p n →+ (L0.map L01.mkQ).toAddSubgroup := AddMonoidHom.mk'
      (fun v ↦ ⟨L01.mkQ ((M 0).mulVec v), ⟨_, mem_padicMatrixColSpan_iff.mpr ⟨v, rfl⟩, rfl⟩⟩)
      fun _ _ ↦ Subtype.ext (by
        change L01.mkQ _ = L01.mkQ _ + L01.mkQ _; rw [Matrix.mulVec_add, map_add])
    have hφ_ker : φ.ker = L1.toAddSubgroup := by
      ext v; rw [show v ∈ φ.ker ↔ L01.mkQ ((M 0).mulVec v) = 0 from
          ⟨fun hv ↦ congrArg Subtype.val hv, fun hv ↦ Subtype.ext hv⟩, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, show L01 = padicMatrixColSpan (M 0 * M 1) from rfl,
        padicMatrixColSpan_mul, Submodule.mem_map, Submodule.mem_toAddSubgroup]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ (hM0_inj huv) ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ fun ⟨_, _, hw, hwc⟩ ↦
        let ⟨v, hv⟩ := mem_padicMatrixColSpan_iff.mp hw; ⟨v, Subtype.ext (hv ▸ hwc)⟩)).trans
      ((addEquivMapSubgroup eqvProd _).trans (addSubgroupCongr hstep1_map)) |>.symm⟩
  refine ⟨fun ⟨⟨eG⟩, heK, ⟨eH⟩⟩ ↦ ?_, fun ⟨⟨N, ⟨eH⟩, ⟨eK⟩⟩, e, he⟩ ↦ ?_⟩
  · obtain ⟨e1⟩ := hstep1_equiv_cok1 heK; let eG' := eqvProd.symm.trans eG
    refine ⟨⟨(padicCokernelFlagStep M 1).map eG'.toAddMonoidHom, ⟨(addEquivMapSubgroup eG' _
      ).symm.trans (e1.trans eH)⟩, ⟨((QuotientAddGroup.congr _ _ eG' rfl).symm.trans
      hCprod_quot.symm).trans heK.some⟩⟩, eG', fun j ↦ ?_⟩
    fin_cases j
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, padicCokernelFlagStep_zero]; simp
    · rfl
    · rw [show (⟨2, by omega⟩ : Fin 3) = Fin.last 2 from rfl, padicCokernelFlagStep_last]
      exact addSubgroup_map_top eG'
  · have hK' : Nonempty (padicMatrixCokernel (M 0) ≃+ K) :=
      ⟨(hCprod_quot.trans (QuotientAddGroup.congr _ N e (he 1))).trans eK⟩
    obtain ⟨e1⟩ := hstep1_equiv_cok1 hK'; exact ⟨⟨eqvProd.trans e⟩, hK',
      ⟨(e1.symm.trans ((addEquivMapSubgroup e _).trans (addSubgroupCongr (he 1)))).trans eH⟩⟩

private lemma joint_measurable_and_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ)
    (G H K : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    [AddCommGroup H] [AddCommGroup K] [Finite K] :
    (piHaar p 2 n).real {M | Nonempty (padicMatrixCokernel (M 0 * M 1) ≃+ G) ∧
        Nonempty (padicMatrixCokernel (M 0) ≃+ K) ∧
        Nonempty (padicMatrixCokernel (M 1) ≃+ H)} =
      (hallSubgroupCount G H K : ℝ) * (Nat.card (G ≃+ G) : ℝ)⁻¹ *
        ((Nat.card (SurjFree n G) : ℝ) / ((Nat.card G : ℝ) ^ n)) * (etaProd p n) ^ 2 := by
  let SubH := {N : AddSubgroup G // Nonempty (N ≃+ H) ∧ Nonempty ((G ⧸ N) ≃+ K)}
  let AutM := Multiplicative (AddAut G)
  let _ : Fintype SubH := Fintype.ofFinite SubH; let _ : Fintype AutM := Fintype.ofFinite _
  let _ : MulAction AutM SubH :=
    { smul := fun α N ↦ ⟨N.1.map α.toAdd.toAddMonoidHom,
        ⟨(addEquivMapSubgroup α.toAdd N.1).symm.trans N.2.1.some⟩,
        ⟨(QuotientAddGroup.congr N.1 _ α.toAdd rfl).symm.trans N.2.2.some⟩⟩
      one_smul := fun N ↦ Subtype.ext (by
        change N.1.map (1 : AutM).toAdd.toAddMonoidHom = N.1
        rw [show (1 : AutM).toAdd.toAddMonoidHom = AddMonoidHom.id G from rfl, AddSubgroup.map_id])
      mul_smul := fun α β N ↦ Subtype.ext (by
        change N.1.map (α * β).toAdd.toAddMonoidHom =
          (N.1.map β.toAdd.toAddMonoidHom).map α.toAdd.toAddMonoidHom
        rw [AddSubgroup.map_map]; rfl) }
  let Orb := MulAction.orbitRel.Quotient AutM SubH; let _ : Fintype Orb := Fintype.ofFinite Orb
  let flagOf (N : SubH) : Fin 3 → AddSubgroup G := ![⊥, N.1, ⊤]
  have hflag_mono (N : SubH) : Monotone (flagOf N) :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [flagOf]
  have hev_congr {N₁ N₂ : SubH} (h : MulAction.orbitRel AutM SubH N₁ N₂)
      (M : Fin 2 → MatP p n) :
      CokernelFlagIsoEvent M G (flagOf N₁) ↔ CokernelFlagIsoEvent M G (flagOf N₂) := by
    obtain ⟨α, hαN⟩ := h; refine ⟨fun ⟨e, he⟩ ↦ ⟨e.trans α.toAdd.symm, fun j ↦ ?_⟩,
      fun ⟨e, he⟩ ↦ ⟨e.trans α.toAdd, fun j ↦ ?_⟩⟩
    · rw [addSubgroup_map_trans, he j]
      fin_cases j
      · simp [flagOf]
      · rw [← hαN]; exact addSubgroup_map_symm α.toAdd _
      · exact addSubgroup_map_top _
    · rw [addSubgroup_map_trans, he j, ← hαN]
      fin_cases j
      · simp [flagOf]
      · rfl
      · exact addSubgroup_map_top _
  let ev (ω : Orb) : Set (Fin 2 → MatP p n) := {M | CokernelFlagIsoEvent M G (flagOf ω.out)}
  have hunion : {M : Fin 2 → MatP p n | Nonempty (padicMatrixCokernel (M 0 * M 1) ≃+ G) ∧
        Nonempty (padicMatrixCokernel (M 0) ≃+ K) ∧
        Nonempty (padicMatrixCokernel (M 1) ≃+ H)} = ⋃ ω : Orb, ev ω := by
    ext M; rw [Set.mem_ofPred_eq, cokernel_two_flag_iff M, Set.mem_iUnion]
    exact ⟨fun ⟨N, hN⟩ ↦ ⟨Quotient.mk'' N,
      (hev_congr (Quotient.exact (Quotient.out_eq (Quotient.mk'' N)).symm) M).mp hN⟩,
      fun ⟨ω, hω⟩ ↦ ⟨ω.out, hω⟩⟩
  have hdisj : Pairwise (fun ω₁ ω₂ ↦ Disjoint (ev ω₁) (ev ω₂)) := fun ω₁ ω₂ hne ↦
    Set.disjoint_left.mpr fun M ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ hne (by
      have hα_act : (Multiplicative.ofAdd (e₁.symm.trans e₂) : AutM) • ω₁.out = ω₂.out :=
        Subtype.ext (by
          change (ω₁.out.1).map (e₁.symm.trans e₂).toAddMonoidHom = ω₂.out.1
          rw [addSubgroup_map_trans, show ω₁.out.1 = flagOf ω₁.out 1 from rfl, ← he₁ 1,
            addSubgroup_map_symm e₁ _, he₂ 1]; rfl)
      rw [← Quotient.out_eq ω₁, ← Quotient.out_eq ω₂, ← hα_act]
      exact (MulAction.orbitRel.Quotient.quotient_smul_eq).symm)
  have hmeas_ev (ω : Orb) : MeasurableSet (ev ω) ∧ (piHaar p 2 n).real (ev ω) =
      (Nat.card (MulAction.stabilizer AutM ω.out) : ℝ)⁻¹ *
        ((Nat.card (SurjFree n G) : ℝ) / ((Nat.card G : ℝ) ^ n)) * (etaProd p n) ^ 2 := by
    obtain ⟨hm, hr⟩ :=
      measurableSet_cokernelFlagIsoEvent G hG (flagOf ω.out) (hflag_mono ω.out) rfl rfl
    refine ⟨hm, ?_⟩
    rw [hr, Nat.card_congr (⟨fun ⟨α, hα⟩ ↦ ⟨Multiplicative.ofAdd α, Subtype.ext (hα 1)⟩,
      fun ⟨α, hα⟩ ↦ ⟨α.toAdd, fun j ↦ by
        fin_cases j
        · simp [flagOf]
        · exact congrArg Subtype.val hα
        · exact addSubgroup_map_top α.toAdd⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ :
      FlagAut G (flagOf ω.out) ≃ MulAction.stabilizer AutM ω.out)]; rfl
  rw [hunion, MeasureTheory.measureReal_iUnion_fintype hdisj fun ω ↦ (hmeas_ev ω).1,
    Finset.sum_congr rfl fun ω _ ↦ (hmeas_ev ω).2]
  have hstab_term (ω : Orb) : (Nat.card (MulAction.stabilizer AutM ω.out) : ℝ)⁻¹ =
      (Nat.card (MulAction.orbit AutM ω.out) : ℝ) * (Nat.card (G ≃+ G) : ℝ)⁻¹ := by
    let _ := Fintype.ofFinite (MulAction.orbit AutM ω.out)
    let _ := Fintype.ofFinite (MulAction.stabilizer AutM ω.out)
    have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := AutM) ω.out
    simp_rw [← Nat.card_eq_fintype_card] at hcard
    rw [Nat.card_congr Multiplicative.toAdd] at hcard
    have hcardR : (Nat.card (MulAction.orbit AutM ω.out) : ℝ) *
        (Nat.card (MulAction.stabilizer AutM ω.out) : ℝ) = (Nat.card (G ≃+ G) : ℝ) := by
      exact_mod_cast hcard
    rw [eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_comm, hcardR]
  simp_rw [hstab_term, ← Finset.sum_mul]
  rw [show ∑ ω : Orb, (Nat.card (MulAction.orbit AutM ω.out) : ℝ) = (hallSubgroupCount G H K : ℝ)
    by exact_mod_cast (show ∑ ω : Orb, Nat.card (MulAction.orbit AutM ω.out) = Nat.card SubH by
      rw [← Nat.card_sigma]
      exact (Nat.card_congr (MulAction.selfEquivSigmaOrbits AutM SubH)).symm)]

/-- **Two-matrix joint cokernel distribution**: for finite abelian $p$-groups $G, H, K$, the Haar
probability that two independent matrices $M_0, M_1 \in M_n(\mathbb{Z}_p)$ satisfy
$\mathrm{cok}(M_0 M_1) \simeq_+ G$, $\mathrm{cok}(M_0) \simeq_+ K$, and
$\mathrm{cok}(M_1) \simeq_+ H$ equals
$$N(G; H, K)\,|\mathrm{Aut}(G)|^{-1} \frac{|\mathrm{Surj}(\mathbb{Z}^n, G)|}{|G|^n}
  \prod_{j=1}^n (1 - p^{-j})^2.$$ -/
theorem pi_padicMatrixHaarProb_two_real_joint (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ)
    (G H K : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    [AddCommGroup H] [AddCommGroup K] [Finite K] :
    (Measure.pi fun _ : Fin 2 ↦ padicMatrixHaarProb p n).real
        {M | Nonempty (padicMatrixCokernel (M 0 * M 1) ≃+ G) ∧
          Nonempty (padicMatrixCokernel (M 0) ≃+ K) ∧
          Nonempty (padicMatrixCokernel (M 1) ≃+ H)} =
      (hallSubgroupCount G H K : ℝ) * (Nat.card (G ≃+ G) : ℝ)⁻¹ *
        ((Nat.card {φ : (Fin n → ℤ) →+ G // Function.Surjective φ} : ℝ) /
          ((Nat.card G : ℝ) ^ n)) *
        (∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹)) ^ 2 := by
  exact joint_measurable_and_eq p n G H K hG

/-- **Two-matrix conditional cokernel formula**: for finite abelian $p$-groups $G, H, K$ such that
$n$-generator surjections exist onto both $H$ and $K$, the conditional probability that
$\mathrm{cok}(M_0 M_1) \simeq_+ G$ given $\mathrm{cok}(M_0) \simeq_+ K$ and
$\mathrm{cok}(M_1) \simeq_+ H$ equals
$$N(G; H, K)\,\frac{|\mathrm{Aut}(H)|\,|\mathrm{Aut}(K)|}{|\mathrm{Aut}(G)|}
  \frac{|\mathrm{Surj}(\mathbb{Z}^n, G)|}
    {|\mathrm{Surj}(\mathbb{Z}^n, H)|\,|\mathrm{Surj}(\mathbb{Z}^n, K)|}.$$ -/
theorem cond_pi_padicMatrixHaarProb_two_real (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ)
    (G H K : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    [AddCommGroup H] [Finite H] (hH : IsAddPGroup p H)
    [AddCommGroup K] [Finite K] (hK : IsAddPGroup p K)
    (hsurjH : Nonempty {φ : (Fin n → ℤ) →+ H // Function.Surjective φ})
    (hsurjK : Nonempty {φ : (Fin n → ℤ) →+ K // Function.Surjective φ}) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin 2 ↦ padicMatrixHaarProb p n)
        {M | Nonempty (padicMatrixCokernel (M 0) ≃+ K) ∧
          Nonempty (padicMatrixCokernel (M 1) ≃+ H)}).real
        {M | Nonempty (padicMatrixCokernel (M 0 * M 1) ≃+ G)} =
      (hallSubgroupCount G H K : ℝ) *
        ((Nat.card (H ≃+ H) : ℝ) * (Nat.card (K ≃+ K) : ℝ) / (Nat.card (G ≃+ G) : ℝ)) *
        ((Nat.card {φ : (Fin n → ℤ) →+ G // Function.Surjective φ} : ℝ) /
          ((Nat.card {φ : (Fin n → ℤ) →+ H // Function.Surjective φ} : ℝ) *
            (Nat.card {φ : (Fin n → ℤ) →+ K // Function.Surjective φ} : ℝ))) := by
  have hp : p.Prime := Fact.out; let μ := piHaar p 2 n
  let S0 : Set (MatP p n) := {A | Nonempty (padicMatrixCokernel A ≃+ K)}
  let S1 : Set (MatP p n) := {A | Nonempty (padicMatrixCokernel A ≃+ H)}
  let S : Set (Fin 2 → MatP p n) := {M | M 0 ∈ S0 ∧ M 1 ∈ S1}
  let T : Set (Fin 2 → MatP p n) := {M | Nonempty (padicMatrixCokernel (M 0 * M 1) ≃+ G)}
  obtain ⟨hS0_meas, hS0_prob⟩ := measurableSet_and_real_cokernel_equiv p n K hK
  obtain ⟨hS1_meas, hS1_prob⟩ := measurableSet_and_real_cokernel_equiv p n H hH
  have hS_meas : MeasurableSet S :=
    (hS0_meas.preimage (measurable_pi_apply 0)).inter (hS1_meas.preimage (measurable_pi_apply 1))
  let e2 := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ MatP p n)
  have hmp2 := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ padicMatrixHaarProb p n)
  have hS_real : μ.real S = (padicMatrixHaarProb p n).real S0 * (padicMatrixHaarProb p n).real S1
      := by rw [show S = e2 ⁻¹' (S0 ×ˢ S1) from rfl, Measure.real_def, Measure.real_def,
        Measure.real_def, ← Measure.map_apply e2.measurable (hS0_meas.prod hS1_meas), hmp2.map_eq,
        Measure.prod_prod, ENNReal.toReal_mul]
  change (ProbabilityTheory.cond μ S).real T = _
  rw [show (ProbabilityTheory.cond μ S).real T = μ.real (S ∩ T) / μ.real S by
      rw [Measure.real_def, Measure.real_def, Measure.real_def,
        ProbabilityTheory.cond_apply hS_meas μ T, ENNReal.toReal_mul, ENNReal.toReal_inv,
        div_eq_inv_mul],
    show S ∩ T = {M : Fin 2 → MatP p n | Nonempty (padicMatrixCokernel (M 0 * M 1) ≃+ G) ∧
        Nonempty (padicMatrixCokernel (M 0) ≃+ K) ∧
        Nonempty (padicMatrixCokernel (M 1) ≃+ H)} by
      ext M; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, T, S0, S1]; tauto,
    pi_padicMatrixHaarProb_two_real_joint p n G H K hG, hS_real, hS0_prob, hS1_prob]
  by_cases h0_count : hallSubgroupCount G H K = 0
  · simp [h0_count]
  · obtain ⟨N, ⟨fH⟩, ⟨fK⟩⟩ :
        Nonempty {N : AddSubgroup G // Nonempty (N ≃+ H) ∧ Nonempty ((G ⧸ N) ≃+ K)} := by
      by_contra h; rw [not_nonempty_iff] at h
      exact h0_count (by rw [hallSubgroupCount_def, Nat.card_eq_zero.mpr (Or.inl h)])
    have hcardG_eq : Nat.card G = Nat.card H * Nat.card K := by
      rw [← N.card_mul_index, Nat.card_congr fH.toEquiv,
        show N.index = Nat.card (G ⧸ N) from rfl, Nat.card_congr fK.toEquiv]
    have heta_ne : (∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹)) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ by
        have hp1 : (1 : ℝ) < (p : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.one_lt_pow j.succ_ne_zero hp.one_lt
        linarith [inv_lt_one_of_one_lt₀ hp1]).ne'
    rw [hcardG_eq, Nat.cast_mul, mul_pow]
    field_simp [Nat.cast_ne_zero.mpr (natCard_addAut_pos H).ne',
      Nat.cast_ne_zero.mpr (natCard_addAut_pos K).ne',
      Nat.cast_ne_zero.mpr (natCard_addAut_pos G).ne',
      card_surjFree_ne_zero H hsurjH, card_surjFree_ne_zero K hsurjK,
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne',
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := K)).ne', heta_ne]

end TwoMatrix

end PaperLib.NumberTheory.CohenLenstra
