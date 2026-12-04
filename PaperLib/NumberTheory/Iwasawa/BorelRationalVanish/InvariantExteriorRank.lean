module

public import PaperLib.NumberTheory.Iwasawa.BorelRationalVanish.CayleyTraceSpan
public import PaperLib.NumberTheory.Iwasawa.BorelRegulator.ArchimedeanPlaceProduct
public import PaperLib.NumberTheory.Iwasawa.BorelRegulator.ExteriorHopfPrimitives
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Exterior Algebras on Symmetric-Space Cartan Complements and Even Vanishing

Building on `CayleyTraceSpan`, this module proves exhaustive odd-degree trace generation for
$\mathrm{SU}(N)$-invariant exterior forms on $\mathfrak{p}_{\mathbb{C}}(N)$ in the stable range
$q < N$ (H. Weyl, *The Classical Groups*, 1939; A. Borel, *Ann. Sci. Éc. Norm. Supér.* (4) **7**
(1974), 235–272, §§7–12), real Cartan parity collapse and rank-$2$ sharpness on
$\mathfrak{p}_{\mathbb{R}}(N)$, and multi-place Archimedean exterior Hopf primitive ranks over $F$.
-/

public section
noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
  PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.ExteriorHopfPrimitives

namespace PaperLib.NumberTheory.Iwasawa.BorelRationalVanish

/-! ### 1. Permutation Cycle-Trace Multilinear Forms and Orbit-Wedge Decomposition -/

section PermTraceCycles

private theorem mat_entry_congr {R : Type*} {N : ℕ} {M₁ M₂ : Matrix (Fin N) (Fin N) R}
    {x₁ x₂ y₁ y₂ : Fin N} (hM : M₁ = M₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    M₁ x₁ y₁ = M₂ x₂ y₂ := by
  subst hM; subst hx; subst hy; rfl

/-- Total degree $\sum_{\ell} k_\ell$ of a list of cycle lengths. -/
@[expose]
def traceDegSum : List ℕ → ℕ
  | [] => 0
  | k :: rest => k + traceDegSum rest

/-- Iterated exterior wedge product $\omega_{N, k_1} \wedge \dots \wedge \omega_{N, k_s}$ of
`alternatingTraceForm R N k` along a list of cycle lengths. -/
@[expose]
def altTraceWedge (R : Type*) [CommRing R] (N : ℕ) :
    (L : List ℕ) → Matrix (Fin N) (Fin N) R [⋀^Fin (traceDegSum L)]→ₗ[R] R
  | [] => AlternatingMap.constOfIsEmpty R (Matrix (Fin N) (Fin N) R) (Fin 0) 1
  | k :: rest => altWedge k (traceDegSum rest) (alternatingTraceForm R N k) (altTraceWedge R N rest)

/-- Permutation cycle-trace multilinear form
$T_\sigma(A_0, \dots, A_{q-1}) = \sum_{f : \mathrm{Fin}\,q \to \mathrm{Fin}\,N}
\prod_{r \in \mathrm{Fin}\,q} A_r(f(r), f(\sigma(r)))$. -/
@[expose]
def permTraceForm (R : Type*) [CommRing R] (N q : ℕ) (σ : Equiv.Perm (Fin q)) :
    (Fin q → Matrix (Fin N) (Fin N) R) →ₘₗ[R] R :=
  ∑ f : Fin q → Fin N,
    (MultilinearMap.mkPiAlgebra R (Fin q) R).compLinearMap fun r ↦
      ({ toFun := fun A ↦ A (f r) (f (σ r)), map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : Matrix (Fin N) (Fin N) R →ₗ[R] R)

/-- Explicit index-contraction expansion of `permTraceForm`. -/
@[scoped simp]
theorem permTraceForm_apply (R : Type*) [CommRing R] (N q : ℕ) (σ : Equiv.Perm (Fin q))
    (A : Fin q → Matrix (Fin N) (Fin N) R) :
    permTraceForm R N q σ A = ∑ f : Fin q → Fin N, ∏ r : Fin q, A r (f r) (f (σ r)) := by
  rw [permTraceForm, sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Every commutator Lie derivative $\mathcal{L}_M$ annihilates `permTraceForm R N q σ`. -/
theorem lieDerivMultilin_permTraceForm_eq_zero (R : Type*) [CommRing R] (N q : ℕ)
    (σ : Equiv.Perm (Fin q)) (M : Matrix (Fin N) (Fin N) R)
    (A : Fin q → Matrix (Fin N) (Fin N) R) :
    lieDerivMultilin M (permTraceForm R N q σ) A = 0 := by
  rw [lieDerivMultilin_def]; simp only [permTraceForm_apply]
  let T₁ (r : Fin q) (f : Fin q → Fin N) (x : Fin N) : R :=
    M (f r) x * A r x (f (σ r)) * ∏ s ∈ Finset.univ.erase r, A s (f s) (f (σ s))
  let T₂ (r' : Fin q) (f' : Fin q → Fin N) (y : Fin N) : R :=
    A r' (f' r') y * M y (f' (σ r')) * ∏ s ∈ Finset.univ.erase r', A s (f' s) (f' (σ s))
  have hterm : ∀ (r : Fin q) (f : Fin q → Fin N),
      (∏ s : Fin q, Function.update A r (M * A r - A r * M) s (f s) (f (σ s))) =
        (∑ x : Fin N, T₁ r f x) - (∑ y : Fin N, T₂ r f y) := fun r f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    have her : ∏ s ∈ Finset.univ.erase r,
        Function.update A r (M * A r - A r * M) s (f s) (f (σ s)) =
        ∏ s ∈ Finset.univ.erase r, A s (f s) (f (σ s)) :=
      Finset.prod_congr rfl fun s hs ↦
        mat_entry_congr (Function.update_of_ne (Finset.mem_erase.mp hs).1 _ A) rfl rfl
    rw [her, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_mul, Finset.sum_mul,
      Finset.sum_mul]
  simp only [hterm, Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr ?_
  rw [← Equiv.sum_comp (σ⁻¹ : Fin q ≃ Fin q) fun r' ↦ ∑ f' : Fin q → Fin N, ∑ y : Fin N, T₂ r' f' y]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let F₁ (p : (Fin q → Fin N) × Fin N) : R := T₁ r p.1 p.2
  let F₂ (p : (Fin q → Fin N) × Fin N) : R := T₂ (σ⁻¹ r) p.1 p.2
  change (∑ f, ∑ x, F₁ (f, x)) = ∑ f', ∑ y, F₂ (f', y)
  rw [← Fintype.sum_prod_type, ← Fintype.sum_prod_type]
  let e : (Fin q → Fin N) × Fin N ≃ (Fin q → Fin N) × Fin N :=
    { toFun := fun ⟨f, x⟩ ↦ (Function.update f r x, f r)
      invFun := fun ⟨f', y⟩ ↦ (Function.update f' r y, f' r)
      left_inv := fun ⟨f, x⟩ ↦ by simp
      right_inv := fun ⟨f', y⟩ ↦ by simp }
  refine Fintype.sum_equiv e F₁ F₂ fun ⟨f, x⟩ ↦ ?_
  change T₁ r f x = T₂ (σ⁻¹ r) (Function.update f r x) (f r)
  dsimp only [T₁, T₂]
  let r' : Fin q := σ⁻¹ r
  have hr' : σ r' = r := σ.apply_symm_apply r
  let f' : Fin q → Fin N := Function.update f r x
  have hf'r : f' r = x := Function.update_self r x f
  by_cases hrr : r' = r
  · have hprod : (∏ s ∈ Finset.univ.erase r', A s (f' s) (f' (σ s))) =
        ∏ s ∈ Finset.univ.erase r, A s (f s) (f (σ s)) := by
      rw [hrr]; refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      have hσsr : σ s ≠ r := fun h ↦ hsr (σ.injective (h.trans (hrr ▸ hr').symm))
      exact mat_entry_congr rfl (Function.update_of_ne hsr x f) (Function.update_of_ne hσsr x f)
    have hA1 : A r' (f' r') (f r) = A r x (f (σ r)) :=
      mat_entry_congr (congrArg A hrr) (by rw [hrr]; exact hf'r)
        (congrArg f (hr'.symm.trans (congrArg σ hrr)))
    have hM1 : M (f r) (f' (σ r')) = M (f r) x :=
      mat_entry_congr rfl rfl (by rw [hr']; exact hf'r)
    change M (f r) x * A r x (f (σ r)) * ∏ s ∈ Finset.univ.erase r, A s (f s) (f (σ s)) =
      A r' (f' r') (f r) * M (f r) (f' (σ r')) * ∏ s ∈ Finset.univ.erase r', A s (f' s) (f' (σ s))
    rw [hprod, hA1, hM1]; ring
  · have hmem1 : r' ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrr, Finset.mem_univ _⟩
    have hmem2 : r ∈ Finset.univ.erase r' := Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ _⟩
    change M (f r) x * A r x (f (σ r)) * ∏ s ∈ Finset.univ.erase r, A s (f s) (f (σ s)) =
      A r' (f' r') (f r) * M (f r) (f' (σ r')) * ∏ s ∈ Finset.univ.erase r', A s (f' s) (f' (σ s))
    rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ hmem1,
      ← Finset.mul_prod_erase (Finset.univ.erase r') _ hmem2, Finset.erase_right_comm]
    have hσr_ne : σ r ≠ r := fun h ↦ hrr (σ.injective (hr'.trans h.symm))
    have hprod : (∏ s ∈ (Finset.univ.erase r').erase r, A s (f' s) (f' (σ s))) =
        ∏ s ∈ (Finset.univ.erase r').erase r, A s (f s) (f (σ s)) := by
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      have hsr' : s ≠ r' := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have hσsr : σ s ≠ r := fun h ↦ hsr' (σ.injective (h.trans hr'.symm))
      exact mat_entry_congr rfl (Function.update_of_ne hsr x f) (Function.update_of_ne hσsr x f)
    have hAr' : A r' (f' r') (f r) = A r' (f r') (f (σ r')) :=
      mat_entry_congr rfl (Function.update_of_ne hrr x f) (congrArg f hr'.symm)
    have hM1 : M (f r) (f' (σ r')) = M (f r) x := mat_entry_congr rfl rfl (by rw [hr']; exact hf'r)
    have hAr : A r (f' r) (f' (σ r)) = A r x (f (σ r)) :=
      mat_entry_congr rfl hf'r (Function.update_of_ne hσr_ne x f)
    rw [hprod, hAr', hM1, hAr]; ring

private theorem permTraceForm_single_injective {R : Type*} [CommRing R] {N q : ℕ}
    {i : Fin q → Fin N} (hi : Function.Injective i) (σ π : Equiv.Perm (Fin q)) :
    permTraceForm R N q σ (fun r ↦ Matrix.single (i r) (i (π r)) 1) =
      if σ = π then 1 else 0 := by
  rw [permTraceForm_apply, Finset.sum_eq_single i]
  · split_ifs with h
    · subst h; simp
    · obtain ⟨r, hr⟩ : ∃ r, σ r ≠ π r := by
        by_contra hall; push Not at hall; exact h (Equiv.ext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hi.ne hr.symm])
  · intro f _ hf
    obtain ⟨r, hr⟩ : ∃ r, f r ≠ i r := by by_contra hall; push Not at hall; exact hf (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr.symm])
  · intro habs; exact False.elim (habs (Finset.mem_univ i))

private def finConsEquiv (N n : ℕ) : Fin N × (Fin n → Fin N) ≃ (Fin (n + 1) → Fin N) where
  toFun p := Fin.cons p.1 p.2
  invFun g := (g 0, Fin.tail g)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext; simp [Fin.tail])
  right_inv g := Fin.cons_self_tail g

private theorem orderedMatrixProd_entry_sum {R : Type*} [CommRing R] {N : ℕ} :
    ∀ (n : ℕ) (Y : Fin (n + 1) → Matrix (Fin N) (Fin N) R) (x y : Fin N),
      orderedMatrixProd R N (n + 1) Y x y = ∑ g : Fin n → Fin N,
        ∏ t : Fin (n + 1),
          Y t (Fin.cons (α := fun _ ↦ Fin N) x g t) (Fin.snoc (α := fun _ ↦ Fin N) g y t) := by
  intro n; induction n with
  | zero =>
    intro Y x y; rw [orderedMatrixProd_one, Fintype.sum_unique, Fin.prod_univ_one]
    simp [Fin.cons, Fin.snoc]
  | succ n ih =>
    intro Y x y
    rw [orderedMatrixProd_succ, Matrix.mul_apply]
    let eCons := finConsEquiv N n
    let G (g : Fin (n + 1) → Fin N) : R :=
      ∏ t : Fin (n + 2),
        Y t (Fin.cons (α := fun _ ↦ Fin N) x g t) (Fin.snoc (α := fun _ ↦ Fin N) g y t)
    change (∑ z : Fin N, Y 0 x z * orderedMatrixProd R N (n + 1) (fun i ↦ Y i.succ) z y) =
      ∑ g : Fin (n + 1) → Fin N, G g
    rw [← eCons.sum_comp G, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ih (fun i ↦ Y i.succ) z y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    change Y 0 x z * (∏ s : Fin (n + 1),
        Y s.succ (Fin.cons (α := fun _ ↦ Fin N) z g' s) (Fin.snoc (α := fun _ ↦ Fin N) g' y s)) =
      ∏ t : Fin (n + 2), Y t (Fin.cons (α := fun _ ↦ Fin N) x (Fin.cons z g') t)
        (Fin.snoc (α := fun _ ↦ Fin N) (Fin.cons z g') y t)
    conv_rhs => rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * · : R → R → R) rfl (Finset.prod_congr rfl fun s _ ↦ ?_)
    have hs_r : Fin.snoc (α := fun _ ↦ Fin N) (Fin.cons z g') y s.succ =
        Fin.snoc (α := fun _ ↦ Fin N) g' y s := by
      simp only [Fin.snoc]; split_ifs with h1 h2
      · simp only [cast_eq]
        rw [show s.succ.castLT h1 = (s.castLT h2).succ by ext; simp, Fin.cons_succ]
      · exfalso; simp only [Fin.val_succ] at h1; omega
      · exfalso; simp only [Fin.val_succ] at h1; omega
      · rfl
    have hc_l : Fin.cons (α := fun _ ↦ Fin N) z g' s =
        Fin.cons (α := fun _ ↦ Fin N) x (Fin.cons (α := fun _ ↦ Fin N) z g') s.succ :=
      (Fin.cons_succ (α := fun _ ↦ Fin N) x (Fin.cons (α := fun _ ↦ Fin N) z g') s).symm
    exact mat_entry_congr rfl hc_l hs_r.symm

private def cycNext {k : ℕ} (hk : 1 ≤ k) (t : Fin k) : Fin k :=
  if h : t.1 + 1 < k then ⟨t.1 + 1, h⟩ else ⟨0, hk⟩

private theorem multilinearTraceForm_eq_cycle_sum {R : Type*} [CommRing R] {N k : ℕ} (hk : 1 ≤ k)
    (Y : Fin k → Matrix (Fin N) (Fin N) R) :
    multilinearTraceForm R N k Y =
      ∑ f : Fin k → Fin N, ∏ t : Fin k, Y t (f t) (f (cycNext hk t)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [multilinearTraceForm_apply, Matrix.trace]
  simp only [Matrix.diag_apply, orderedMatrixProd_entry_sum n Y]
  let eCons := finConsEquiv N n
  let H (p : Fin N × (Fin n → Fin N)) : R :=
    ∏ t : Fin (n + 1),
      Y t (Fin.cons (α := fun _ ↦ Fin N) p.1 p.2 t) (Fin.snoc (α := fun _ ↦ Fin N) p.2 p.1 t)
  change (∑ x : Fin N, ∑ g : Fin n → Fin N, H (x, g)) = _
  rw [← Fintype.sum_prod_type, ← eCons.symm.sum_comp H]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  change (∏ t : Fin (n + 1),
    Y t (Fin.cons (α := fun _ ↦ Fin N) (f 0) (Fin.tail f) t)
      (Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail f) (f 0) t)) = _
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hcons : Fin.cons (α := fun _ ↦ Fin N) (f 0) (Fin.tail f) t = f t :=
    congrFun (Fin.cons_self_tail f) t
  have hsnoc : Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail f) (f 0) t = f (cycNext hk t) := by
    simp only [Fin.snoc, cycNext]
    by_cases ht : t.1 < n
    · simp only [ht, Nat.succ_lt_succ ht, ↓reduceDIte, Fin.tail]
      congr 1
    · have hnot : ¬ t.1 + 1 < n + 1 := by omega
      simp only [ht, hnot, ↓reduceDIte]; rfl
  exact mat_entry_congr rfl hcons hsnoc

private theorem alternatization_domDomCongr_perm {R E : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] {q : ℕ} (M : (Fin q → E) →ₘₗ[R] R) (γ : Equiv.Perm (Fin q)) :
    MultilinearMap.alternatization (M.domDomCongr γ) =
      Equiv.Perm.sign γ • MultilinearMap.alternatization M := by
  ext v
  simp only [MultilinearMap.alternatization_def, sum_apply, smul_apply,
    MultilinearMap.domDomCongr_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun ρ ↦ ?_
  have hsign : Equiv.Perm.sign ρ = Equiv.Perm.sign γ * Equiv.Perm.sign (ρ * γ) := by
    rw [map_mul, ← mul_assoc, mul_comm (Equiv.Perm.sign γ), mul_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign γ) with h | h <;> simp [h]
  rw [hsign, mul_smul]; rfl

private theorem altWedge_domDomCongr_right {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {p d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : E [⋀^Fin p]→ₗ[R] R) (β : E [⋀^Fin d₁]→ₗ[R] R) :
    altWedge p d₂ α (β.domDomCongr (finCongr hd)) =
      (altWedge p d₁ α β).domDomCongr (finCongr (congrArg (p + ·) hd)) := by
  subst hd; rfl

/-- **Orbit-Wedge Decomposition**: for every permutation $\sigma \in \mathfrak{S}_q$,
`MultilinearMap.alternatization (permTraceForm R N q σ)` equals $\varepsilon$ times an iterated
exterior wedge product `altTraceWedge R N L` of positive cycle lengths summing to $q$. -/
theorem alternatization_permTraceForm_exists_wedge (R : Type*) [CommRing R] (N : ℕ) :
    ∀ (q : ℕ) (σ : Equiv.Perm (Fin q)),
      ∃ (L : List ℕ) (hq : traceDegSum L = q) (ε : ℤˣ),
        (∀ k ∈ L, 1 ≤ k) ∧
          MultilinearMap.alternatization (permTraceForm R N q σ) =
            ε • (altTraceWedge R N L).domDomCongr (finCongr hq) := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro σ
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · refine ⟨[], rfl, 1, by simp, ?_⟩
      ext A; simp [MultilinearMap.alternatization_def, permTraceForm_apply, altTraceWedge]; rfl
    · let z₀ : Fin q := ⟨0, hq_pos⟩
      have hex_per : ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) z₀ = z₀ := by
        obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (σ ^ n) z₀
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine ⟨b - a, by omega, ?_⟩
          rw [show b = a + (b - a) by omega, pow_add, Equiv.Perm.mul_apply] at heq
          exact (σ ^ a).injective heq.symm
        · refine ⟨a - b, by omega, ?_⟩
          rw [show a = b + (a - b) by omega, pow_add, Equiv.Perm.mul_apply] at heq
          exact (σ ^ b).injective heq
      classical
      let k : ℕ := Nat.find hex_per
      have hk_pos : 1 ≤ k := (Nat.find_spec hex_per).1
      have hk_per : (σ ^ k) z₀ = z₀ := (Nat.find_spec hex_per).2
      have hk_min : ∀ m : ℕ, m < k → 1 ≤ m → (σ ^ m) z₀ ≠ z₀ :=
        fun m hlt hm hp ↦ Nat.find_min hex_per hlt ⟨hm, hp⟩
      let cyc : Fin k → Fin q := fun t ↦ (σ ^ t.1) z₀
      have hcyc_inj : Function.Injective cyc := by
        intro t₁ t₂ h; by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have heq : (σ ^ t₁.1) ((σ ^ (t₂.1 - t₁.1)) z₀) = (σ ^ t₁.1) z₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show t₁.1 + (t₂.1 - t₁.1) = t₂.1 by omega]
            exact h.symm
          exact hk_min (t₂.1 - t₁.1) (by omega) (by omega) ((σ ^ t₁.1).injective heq)
        · have heq : (σ ^ t₂.1) ((σ ^ (t₁.1 - t₂.1)) z₀) = (σ ^ t₂.1) z₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show t₂.1 + (t₁.1 - t₂.1) = t₁.1 by omega]
            exact h
          exact hk_min (t₁.1 - t₂.1) (by omega) (by omega) ((σ ^ t₂.1).injective heq)
      have hkq_le : k ≤ q := by simpa using Fintype.card_le_of_injective cyc hcyc_inj
      let C : Finset (Fin q) := Finset.univ.image cyc
      have hC_card : C.card = k := by
        rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
      have hC_fwd : ∀ t : Fin k, σ (cyc t) = cyc (cycNext hk_pos t) := fun t ↦ by
        rw [show σ (cyc t) = (σ ^ (t.1 + 1)) z₀ by rw [pow_succ', Equiv.Perm.mul_apply]]
        simp only [cycNext]; split_ifs with ht
        · rfl
        · simpa [cyc, show t.1 + 1 = k by omega] using hk_per
      have hC_im : C.image σ ⊆ C := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hC_fwd t]; exact Finset.mem_image_of_mem cyc (Finset.mem_univ _)
      have hC_eq : C.image σ = C :=
        Finset.eq_of_subset_of_card_le hC_im (by rw [Finset.card_image_of_injective _ σ.injective])
      have hC_iff : ∀ x : Fin q, σ x ∈ C ↔ x ∈ C := fun x ↦
        ⟨fun hx ↦ by
          rw [← hC_eq] at hx; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
          rwa [← σ.injective hyx],
         fun hx ↦ hC_im (Finset.mem_image_of_mem σ hx)⟩
      have hcompl_card : Fintype.card {x : Fin q // x ∉ C} = q - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hC_card]
      let eRest : Fin (q - k) ≃ {x : Fin q // x ∉ C} :=
        Fintype.equivOfCardEq ((Fintype.card_fin (q - k)).trans hcompl_card.symm)
      let σRest : Equiv.Perm {x : Fin q // x ∉ C} :=
        { toFun := fun x ↦ ⟨σ x.1, mt (hC_iff x.1).mp x.2⟩
          invFun := fun x ↦ ⟨σ⁻¹ x.1, fun h ↦ x.2 (by simpa using (hC_iff (σ⁻¹ x.1)).mpr h)⟩
          left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
      let σ' : Equiv.Perm (Fin (q - k)) := eRest.trans (σRest.trans eRest.symm)
      let β_fn : Fin k ⊕ Fin (q - k) → Fin q
        | Sum.inl t => cyc t
        | Sum.inr s => (eRest s).1
      have hβ_inj : Function.Injective β_fn := by
        rintro (t₁ | s₁) (t₂ | s₂) h
        · exact congrArg Sum.inl (hcyc_inj h)
        · change cyc t₁ = (eRest s₂).1 at h
          exact False.elim ((eRest s₂).2 (h ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ t₁)))
        · change (eRest s₁).1 = cyc t₂ at h
          exact False.elim ((eRest s₁).2
            (h.symm ▸ Finset.mem_image_of_mem cyc (Finset.mem_univ t₂)))
        · exact congrArg Sum.inr (eRest.injective (Subtype.ext h))
      have hkq : k + (q - k) = q := Nat.add_sub_of_le hkq_le
      have hβ_bij : Function.Bijective β_fn :=
        (Fintype.bijective_iff_injective_and_card β_fn).mpr
          ⟨hβ_inj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
            hkq]⟩
      let β : Fin k ⊕ Fin (q - k) ≃ Fin q := Equiv.ofBijective β_fn hβ_bij
      let γ : Equiv.Perm (Fin q) := β.symm.trans (finSumFinEquiv.trans (finCongr hkq))
      have hfac : (permTraceForm R N q σ).domDomCongr γ =
          (((LinearMap.mul' R R).compMultilinearMap
            ((multilinearTraceForm R N k).domCoprod
              (permTraceForm R N (q - k) σ'))).domDomCongr finSumFinEquiv).domDomCongr
            (finCongr hkq) := by
        ext B
        simp only [MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
          MultilinearMap.domCoprod_apply, LinearMap.mul'_apply, multilinearTraceForm_eq_cycle_sum
          hk_pos, permTraceForm_apply]
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        let P_lhs (f : Fin q → Fin N) : R := ∏ r : Fin q, B (γ r) (f r) (f (σ r))
        let P_pair (p : (Fin k → Fin N) × (Fin (q - k) → Fin N)) : R :=
          (∏ t : Fin k,
            B (finCongr hkq (finSumFinEquiv (Sum.inl t))) (p.1 t) (p.1 (cycNext hk_pos t))) *
          (∏ s : Fin (q - k),
            B (finCongr hkq (finSumFinEquiv (Sum.inr s))) (p.2 s) (p.2 (σ' s)))
        change (∑ f : Fin q → Fin N, P_lhs f) =
          ∑ f₁ : Fin k → Fin N, ∑ f₂ : Fin (q - k) → Fin N, P_pair (f₁, f₂)
        rw [← Fintype.sum_prod_type]
        let eFun : (Fin k → Fin N) × (Fin (q - k) → Fin N) ≃ (Fin q → Fin N) :=
          (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (q - k)) (Fin N)).symm.trans
            (Equiv.arrowCongr β (Equiv.refl (Fin N)))
        refine Fintype.sum_equiv eFun.symm P_lhs P_pair fun f ↦ ?_
        dsimp only [P_lhs, P_pair]
        rw [← β.prod_comp, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          have h1 : γ (β (Sum.inl t)) = finCongr hkq (finSumFinEquiv (Sum.inl t)) := by simp [γ]
          have h2 : (eFun.symm f).1 t = f (β (Sum.inl t)) := rfl
          have h3 : (eFun.symm f).1 (cycNext hk_pos t) = f (σ (β (Sum.inl t))) := by
            change f (cyc (cycNext hk_pos t)) = f (σ (cyc t))
            rw [hC_fwd t]
          exact mat_entry_congr (congrArg B h1) h2.symm h3.symm
        · refine Finset.prod_congr rfl fun s _ ↦ ?_
          have h1 : γ (β (Sum.inr s)) = finCongr hkq (finSumFinEquiv (Sum.inr s)) := by simp [γ]
          have h2 : (eFun.symm f).2 s = f (β (Sum.inr s)) := rfl
          have h3 : (eFun.symm f).2 (σ' s) = f (σ (β (Sum.inr s))) := by
            change f (eRest (eRest.symm (σRest (eRest s)))).1 = f (σ (eRest s).1)
            rw [eRest.apply_symm_apply]; rfl
          exact mat_entry_congr (congrArg B h1) h2.symm h3.symm
      obtain ⟨L', hL'_deg, ε', hL'_pos, ih_eq⟩ := ih (q - k) (by omega) σ'
      have htot : traceDegSum (k :: L') = q := by simp [traceDegSum, hL'_deg, hkq]
      refine ⟨k :: L', htot, (Equiv.Perm.sign γ)⁻¹ * ε', ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hk_pos
        · exact hL'_pos m hm'
      · have halt := congrArg MultilinearMap.alternatization hfac
        have hcongr_alt : ∀ {p : ℕ}
            (M : (Fin p → Matrix (Fin N) (Fin N) R) →ₘₗ[R] R) (hp : p = q),
            MultilinearMap.alternatization (M.domDomCongr (finCongr hp)) =
              (MultilinearMap.alternatization M).domDomCongr (finCongr hp) := by
          rintro _ M rfl; ext; rfl
        rw [alternatization_domDomCongr_perm, hcongr_alt _ hkq, alternatization_mul_eq_altWedge,
          ← alternatingTraceForm_def, ih_eq, Units.smul_def ε', map_zsmul, ← Units.smul_def,
          altWedge_domDomCongr_right hL'_deg] at halt
        have hcancel : MultilinearMap.alternatization (permTraceForm R N q σ) =
            (Equiv.Perm.sign γ)⁻¹ • (Equiv.Perm.sign γ •
              MultilinearMap.alternatization (permTraceForm R N q σ)) := by
          rw [smul_smul, inv_mul_cancel, one_smul]
        rw [hcancel, halt]
        ext B
        simp only [AlternatingMap.domDomCongr_apply, altTraceWedge, smul_apply, smul_smul]
        exact congrArg _ (congrArg _ rfl)

end PermTraceCycles

/-! ### 2. Unitary Trace Generation and Even Decomposability on $\mathfrak{p}_{\mathbb{C}}$ -/

section UnitaryExteriorRank

/-- Total topological degree $\sum_{\ell} (2 j_\ell - 1)$ of a list of unitary trace weights. -/
@[expose]
def oddTraceDeg : List ℕ → ℕ
  | [] => 0
  | j :: rest => (2 * j - 1) + oddTraceDeg rest

/-- Iterated exterior wedge product $\beta_{N, j_1} \wedge \dots \wedge \beta_{N, j_s}$ on
`hermCartanSpace N`. -/
@[expose]
def hermTraceWedge (N : ℕ) : (L : List ℕ) → hermCartanSpace N [⋀^Fin (oddTraceDeg L)]→ₗ[ℝ] ℝ
  | [] => AlternatingMap.constOfIsEmpty ℝ (hermCartanSpace N) (Fin 0) 1
  | j :: rest => altWedge (2 * j - 1) (oddTraceDeg rest) (hermTraceSubspace N j)
      (hermTraceWedge N rest)

/-- Every `hermTraceWedge N L` is $\mathrm{SU}(N)$-invariant. -/
theorem hermTraceWedge_mem_inv (N : ℕ) (L : List ℕ) :
    hermTraceWedge N L ∈ unitaryInvSubmodule N (oddTraceDeg L) := by
  induction L with
  | nil => intro _; ext _; rfl
  | cons j rest ih =>
    exact mem_unitaryInvSubmodule_altWedge (hermTraceSubspace_mem_inv N j) ih

/-- $\mathbb{R}$-submodule of alternating $q$-forms on `hermCartanSpace N` spanned by exterior
wedge products of odd-degree Hermitian trace forms $\beta_{N, j}$ ($2 \le j \le N$). -/
@[expose]
def unitaryTraceSpan (N q : ℕ) : Submodule ℝ (hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ) :=
  Submodule.span ℝ
    {ω | ∃ (L : List ℕ) (hq : oddTraceDeg L = q),
      (∀ j ∈ L, 2 ≤ j ∧ j ≤ N) ∧ ω = (hermTraceWedge N L).domDomCongr (finCongr hq)}

/-- `unitaryTraceSpan N q` lies inside `unitaryInvSubmodule N q`. -/
theorem unitaryTraceSpan_le_inv (N q : ℕ) :
    unitaryTraceSpan N q ≤ unitaryInvSubmodule N q := by
  rw [unitaryTraceSpan, Submodule.span_le]
  rintro _ ⟨L, hq, _, rfl⟩ U
  ext X; exact AlternatingMap.congr_fun (hermTraceWedge_mem_inv N L U) (X ∘ finCongr hq)

private theorem single_mul_ne {R : Type*} [NonUnitalNonAssocSemiring R] {N : ℕ}
    (i : Fin N) {j k : Fin N} (l : Fin N) (h : j ≠ k) (u v : R) :
    Matrix.single i j u * Matrix.single k l v = 0 := by
  ext x y; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmj : m = j
  · subst hmj; simp [Matrix.single_apply, h.symm]
  · simp [Matrix.single_apply, Ne.symm hmj]

private theorem multilin_eq_zero_of_single {K : Type*} [CommRing K] {N q : ℕ}
    (Ψ : (Fin q → Matrix (Fin N) (Fin N) K) →ₘₗ[K] K)
    (hsingle : ∀ idx : Fin q → Fin N × Fin N,
      Ψ (fun r ↦ Matrix.single (idx r).1 (idx r).2 1) = 0) :
    ∀ Z : Fin q → Matrix (Fin N) (Fin N) K, Ψ Z = 0 := by
  suffices hstep : ∀ (m : ℕ), m ≤ q → ∀ Z : Fin q → Matrix (Fin N) (Fin N) K,
      (∀ r : Fin q, m ≤ r.1 → ∃ p : Fin N × Fin N, Z r = Matrix.single p.1 p.2 1) → Ψ Z = 0 from
    fun Z ↦ hstep q le_rfl Z fun _ hr ↦ False.elim (by omega)
  intro m; induction m with
  | zero =>
    intro _ Z hZ
    choose idx hidx using fun r : Fin q ↦ hZ r (Nat.zero_le _)
    rw [show Z = fun r ↦ Matrix.single (idx r).1 (idx r).2 1 from funext hidx]; exact hsingle idx
  | succ m ih =>
    intro hm Z hZ
    let r₀ : Fin q := ⟨m, hm⟩
    have hexp : Z r₀ = ∑ p : Fin N × Fin N, Z r₀ p.1 p.2 • Matrix.single p.1 p.2 1 := by
      ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp; simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        split_ifs with h
        · exact False.elim (hp (Prod.ext h.1 h.2))
        · rw [mul_zero]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    have hsum_upd : ∀ s : Finset (Fin N × Fin N),
        Ψ (Function.update Z r₀ (∑ p ∈ s, Z r₀ p.1 p.2 • Matrix.single p.1 p.2 1)) =
          ∑ p ∈ s, Z r₀ p.1 p.2 • Ψ (Function.update Z r₀ (Matrix.single p.1 p.2 1)) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact Ψ.map_coord_zero r₀ (Function.update_self r₀ 0 Z)
      | insert p₀ s hp₀ ihs =>
        rw [Finset.sum_insert hp₀, Ψ.map_update_add, Ψ.map_update_smul, RingHom.id_apply, ihs,
          Finset.sum_insert hp₀]
    conv_lhs => rw [← Function.update_eq_self r₀ Z, hexp]
    rw [hsum_upd]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [ih (by omega) _ fun r hr ↦ ?_, smul_zero]
    by_cases hrr : r = r₀
    · subst hrr; exact ⟨p, Function.update_self r₀ _ Z⟩
    · rw [Function.update_of_ne hrr]
      have hne_val : r.1 ≠ m := Fin.val_ne_of_ne hrr
      exact hZ r (by omega)

private def signedPermMat {N : ℕ} (τ : Equiv.Perm (Fin N)) (u : Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun x y ↦ if x = τ y then (if x = u then ((Equiv.Perm.sign τ : ℤ) : ℝ) else 1) else 0

private theorem signedPermMat_orthog {N : ℕ} (τ : Equiv.Perm (Fin N)) (u : Fin N) :
    signedPermMat τ u * (signedPermMat τ u)ᵀ = 1 := by
  ext x z; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (τ⁻¹ x)]
  · simp only [signedPermMat, Matrix.transpose_apply, Matrix.of_apply]
    rw [show τ (τ⁻¹ x) = x from τ.apply_symm_apply x]
    by_cases hxz : x = z
    · subst hxz
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
        by_cases hxu : x = u <;> simp [h, hxu]
    · simp [hxz, Ne.symm hxz]
  · intro y _ hy; simp [signedPermMat, show x ≠ τ y from fun h ↦ hy (by simp [h])]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))

private theorem signedPermMat_det {N : ℕ} (τ : Equiv.Perm (Fin N)) (u : Fin N) :
    (signedPermMat τ u).det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single τ]
  · rw [Units.smul_def, zsmul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (τ⁻¹ u))]
    have hprod : ∏ y ∈ Finset.univ.erase (τ⁻¹ u), signedPermMat τ u (τ y) y = 1 :=
      Finset.prod_eq_one fun y hy ↦ by
        simp [signedPermMat, show τ y ≠ u from fun h ↦ (Finset.mem_erase.mp hy).1 (by simp [← h])]
    rw [hprod, mul_one]
    simp only [signedPermMat, Matrix.of_apply, show τ (τ⁻¹ u) = u from τ.apply_symm_apply u,
      ↓reduceIte]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  · intro ρ _ hρ
    have hex : ∃ y : Fin N, ρ y ≠ τ y := by
      by_contra hall; push Not at hall; exact hρ (Equiv.ext hall)
    obtain ⟨y, hy⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ y) (by simp [signedPermMat, hy]), smul_zero]
  · intro habs; exact False.elim (habs (Finset.mem_univ τ))

private theorem signedPermMat_conj_single {N : ℕ} (τ : Equiv.Perm (Fin N)) (u a b : Fin N)
    (ha : τ a ≠ u) (hb : τ b ≠ u) :
    signedPermMat τ u * Matrix.single a b 1 * (signedPermMat τ u)ᵀ =
      Matrix.single (τ a) (τ b) 1 := by
  ext x z; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [signedPermMat, Matrix.of_apply, Matrix.single_apply, and_self, ↓reduceIte, mul_one]
      by_cases hxa : x = τ a <;> by_cases hzb : z = τ b
      · subst hxa; subst hzb; simp [ha, hb]
      · simp [hxa, hzb, Ne.symm hzb]
      · simp [hxa, Ne.symm hxa]
      · simp [hxa, Ne.symm hxa]
    · intro k _ hka; simp [hka.symm]
    · intro habs; exact False.elim (habs (Finset.mem_univ a))
  · intro k _ hkb
    rw [Finset.sum_eq_zero fun m _ ↦ by simp [hkb.symm], zero_mul]
  · intro habs; exact False.elim (habs (Finset.mem_univ b))

private theorem exists_so_conj_injective {N q : ℕ} (hq : q < N)
    {i₁ i₂ : Fin q → Fin N} (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    ∃ g : Matrix (Fin N) (Fin N) ℝ, g * gᵀ = 1 ∧ g.det = 1 ∧
      ∀ a b : Fin q, g * Matrix.single (i₁ a) (i₁ b) 1 * gᵀ = Matrix.single (i₂ a) (i₂ b) 1 := by
  classical
  let S₁ : Finset (Fin N) := Finset.univ.image i₁
  let S₂ : Finset (Fin N) := Finset.univ.image i₂
  have hS₁ : S₁.card = q := by
    rw [Finset.card_image_of_injective _ hi₁, Finset.card_univ, Fintype.card_fin]
  have hS₂ : S₂.card = q := by
    rw [Finset.card_image_of_injective _ hi₂, Finset.card_univ, Fintype.card_fin]
  have hc₁ : Fintype.card {x : Fin N // x ∉ S₁} = N - q := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS₁]
  have hc₂ : Fintype.card {x : Fin N // x ∉ S₂} = N - q := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS₂]
  let eC : {x : Fin N // x ∉ S₁} ≃ {x : Fin N // x ∉ S₂} :=
    Fintype.equivOfCardEq (hc₁.trans hc₂.symm)
  let eI₁_fn : Fin q → {x : Fin N // x ∈ S₁} :=
    fun r ↦ ⟨i₁ r, Finset.mem_image_of_mem i₁ (Finset.mem_univ r)⟩
  let eI₁ : Fin q ≃ {x : Fin N // x ∈ S₁} :=
    Equiv.ofBijective eI₁_fn ((Fintype.bijective_iff_injective_and_card eI₁_fn).mpr
      ⟨fun a b h ↦ hi₁ (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe, hS₁]⟩)
  let τ_fn (x : Fin N) : Fin N :=
    if hx : x ∈ S₁ then i₂ (eI₁.symm ⟨x, hx⟩) else (eC ⟨x, hx⟩).1
  have hτ_inj : Function.Injective τ_fn := by
    intro x y h; dsimp only [τ_fn] at h; split_ifs at h with hx hy
    · exact congrArg Subtype.val (eI₁.symm.injective (hi₂ h))
    · exact False.elim ((eC ⟨y, hy⟩).2 (h ▸ Finset.mem_image_of_mem i₂ (Finset.mem_univ _)))
    · exact False.elim ((eC ⟨x, hx⟩).2 (h.symm ▸ Finset.mem_image_of_mem i₂ (Finset.mem_univ _)))
    · exact congrArg Subtype.val (eC.injective (Subtype.ext h))
  let τ : Equiv.Perm (Fin N) :=
    Equiv.ofBijective τ_fn ((Fintype.bijective_iff_injective_and_card τ_fn).mpr ⟨hτ_inj, rfl⟩)
  have hτ_on : ∀ r : Fin q, τ (i₁ r) = i₂ r := fun r ↦ by
    have hmem : i₁ r ∈ S₁ := Finset.mem_image_of_mem i₁ (Finset.mem_univ r)
    change τ_fn (i₁ r) = i₂ r; simp only [τ_fn, hmem, ↓reduceDIte]
    exact congrArg i₂ (eI₁.symm_apply_apply r)
  have hS₂_lt : S₂.card < (Finset.univ : Finset (Fin N)).card := by
    rw [hS₂, Finset.card_univ, Fintype.card_fin]; exact hq
  obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS₂_lt
  have hu_ne : ∀ r : Fin q, τ (i₁ r) ≠ u := fun r ↦ by
    rw [hτ_on r]; exact fun h ↦ hu_not (h ▸ Finset.mem_image_of_mem i₂ (Finset.mem_univ r))
  refine ⟨signedPermMat τ u, signedPermMat_orthog τ u, signedPermMat_det τ u, fun a b ↦ ?_⟩
  rw [signedPermMat_conj_single τ u (i₁ a) (i₁ b) (hu_ne a) (hu_ne b), hτ_on a, hτ_on b]

private theorem gl_invariant_eq_zero_of_perm_tuples {N q : ℕ} (hq : q < N)
    (Ψ : (Fin q → Matrix (Fin N) (Fin N) ℂ) →ₘₗ[ℂ] ℂ)
    (hlie : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (Z : Fin q → Matrix (Fin N) (Fin N) ℂ),
      lieDerivMultilin M Ψ Z = 0)
    (hperm : ∀ (i : Fin q → Fin N), Function.Injective i → ∀ π : Equiv.Perm (Fin q),
      Ψ (fun r ↦ Matrix.single (i r) (i (π r)) 1) = 0) :
    ∀ Z : Fin q → Matrix (Fin N) (Fin N) ℂ, Ψ Z = 0 := by
  refine multilin_eq_zero_of_single Ψ fun idx ↦ ?_
  have hweight : ∀ (i j : Fin q → Fin N) (x : Fin N),
      (Finset.univ.filter fun r ↦ i r = x).card ≠ (Finset.univ.filter fun r ↦ j r = x).card →
      Ψ (fun r ↦ Matrix.single (i r) (j r) 1) = 0 := by
    intro i j x hne
    have h0 := hlie (Matrix.single x x 1) (fun r ↦ Matrix.single (i r) (j r) 1)
    rw [lieDerivMultilin_def] at h0
    have hcomm : ∀ r : Fin q,
        Matrix.single x x (1 : ℂ) * Matrix.single (i r) (j r) 1 -
          Matrix.single (i r) (j r) 1 * Matrix.single x x 1 =
        ((if i r = x then (1 : ℂ) else 0) - (if j r = x then 1 else 0)) •
          Matrix.single (i r) (j r) 1 := fun r ↦ by
      have h1 : Matrix.single x x (1 : ℂ) * Matrix.single (i r) (j r) 1 =
          (if i r = x then (1 : ℂ) else 0) • Matrix.single (i r) (j r) 1 := by
        by_cases hix : i r = x
        · subst hix; simp [Matrix.single_mul_single_same]
        · simp [hix, single_mul_ne _ _ (Ne.symm hix)]
      have h2 : Matrix.single (i r) (j r) (1 : ℂ) * Matrix.single x x 1 =
          (if j r = x then (1 : ℂ) else 0) • Matrix.single (i r) (j r) 1 := by
        by_cases hjx : j r = x
        · subst hjx; simp [Matrix.single_mul_single_same]
        · simp [hjx, single_mul_ne _ _ hjx]
      rw [h1, h2, ← sub_smul]
    have hsum : (∑ r : Fin q, Ψ (Function.update (fun s ↦ Matrix.single (i s) (j s) 1) r
        (Matrix.single x x 1 * Matrix.single (i r) (j r) 1 -
          Matrix.single (i r) (j r) 1 * Matrix.single x x 1))) =
        (((Finset.univ.filter fun r ↦ i r = x).card : ℂ) -
          ((Finset.univ.filter fun r ↦ j r = x).card : ℂ)) *
          Ψ (fun s ↦ Matrix.single (i s) (j s) 1) := by
      simp only [hcomm, Ψ.map_update_smul, RingHom.id_apply, Function.update_eq_self, smul_eq_mul,
        ← Finset.sum_mul]
      congr 1; rw [Finset.sum_sub_distrib]; simp [Finset.sum_boole]
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
  suffices hrec : ∀ d : ℕ, ∀ (i j : Fin q → Fin N),
      q - (Finset.univ.image i).card ≤ d → Ψ (fun r ↦ Matrix.single (i r) (j r) 1) = 0 from
    hrec q (fun r ↦ (idx r).1) (fun r ↦ (idx r).2) (Nat.sub_le _ _)
  intro d
  induction d with
  | zero =>
    intro i j hd
    have hcard : (Finset.univ.image i).card = q := by
      have hle : (Finset.univ.image i).card ≤ (Finset.univ : Finset (Fin q)).card :=
        Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    have hi_inj : Function.Injective i := by
      by_contra hnot
      obtain ⟨r₁, _, heq, hne⟩ : ∃ r₁ r₂ : Fin q, i r₁ = i r₂ ∧ r₁ ≠ r₂ := by
        simpa [Function.Injective] using hnot
      have hsub : Finset.univ.image i ⊆ (Finset.univ.erase r₁).image i := fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        by_cases hrr : r = r₁
        · subst hrr
          exact heq ▸ Finset.mem_image_of_mem i (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
        · exact Finset.mem_image_of_mem i (Finset.mem_erase.mpr ⟨hrr, Finset.mem_univ _⟩)
      have hlt := (Finset.card_le_card hsub).trans Finset.card_image_le
      have her : (Finset.univ.erase r₁).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin]
      have hqpos : 1 ≤ q := lt_of_le_of_lt (Nat.zero_le r₁.1) r₁.2
      omega
    by_cases hw : ∀ x : Fin N,
        (Finset.univ.filter fun r ↦ i r = x).card = (Finset.univ.filter fun r ↦ j r = x).card
    · have hj_mem : ∀ s : Fin q, ∃ r : Fin q, i r = j s := fun s ↦ by
        have hpos : 0 < (Finset.univ.filter fun r ↦ j r = j s).card :=
          Finset.card_pos.mpr ⟨s, by simp⟩
        rw [← hw (j s), Finset.card_pos] at hpos
        obtain ⟨r, hr⟩ := hpos; exact ⟨r, (Finset.mem_filter.mp hr).2⟩
      choose π_fn hπ_fn using hj_mem
      have hπ_inj : Function.Injective π_fn := by
        intro s₁ s₂ hs
        have hjs : j s₁ = j s₂ := (hπ_fn s₁).symm.trans ((congrArg i hs).trans (hπ_fn s₂))
        by_contra hne
        have hge2 : 2 ≤ (Finset.univ.filter fun r ↦ j r = j s₁).card :=
          Finset.one_lt_card.mpr ⟨s₁, by simp, s₂, by simp [hjs.symm], hne⟩
        have hle1 : (Finset.univ.filter fun r ↦ i r = j s₁).card ≤ 1 := by
          rw [Finset.card_le_one_iff]
          intro a b ha hb
          exact hi_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        rw [hw (j s₁)] at hle1; omega
      let π : Equiv.Perm (Fin q) :=
        Equiv.ofBijective π_fn ((Fintype.bijective_iff_injective_and_card π_fn).mpr ⟨hπ_inj, rfl⟩)
      rw [show (fun r ↦ Matrix.single (i r) (j r) (1 : ℂ)) =
        fun r ↦ Matrix.single (i r) (i (π r)) 1 by
          ext r u v; rw [show π r = π_fn r from rfl, hπ_fn r]]
      exact hperm i hi_inj π
    · push Not at hw; obtain ⟨x, hx⟩ := hw; exact hweight i j x hx
  | succ d ih =>
    intro i j hd
    by_cases hinj : Function.Injective i
    · refine ih i j ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, Nat.sub_self]
      exact Nat.zero_le d
    · by_cases hw : ∀ x : Fin N,
          (Finset.univ.filter fun r ↦ i r = x).card = (Finset.univ.filter fun r ↦ j r = x).card
      · obtain ⟨r₁, r₂, hia, hr12⟩ : ∃ r₁ r₂ : Fin q, i r₁ = i r₂ ∧ r₁ ≠ r₂ := by
          simpa [Function.Injective] using hinj
        have him_lt : (Finset.univ.image i).card < (Finset.univ : Finset (Fin N)).card := by
          have hle : (Finset.univ.image i).card ≤ (Finset.univ : Finset (Fin q)).card :=
            Finset.card_image_le
          rw [Finset.card_univ, Fintype.card_fin] at hle ⊢
          exact lt_of_le_of_lt hle hq
        obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card him_lt
        have hu_i : ∀ r, i r ≠ u :=
          fun r h ↦ hu_not (h ▸ Finset.mem_image_of_mem i (Finset.mem_univ r))
        let i' : Fin q → Fin N := Function.update i r₁ u
        have him_eq : Finset.univ.image i' = insert u (Finset.univ.image i) := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, i']
          refine ⟨?_, ?_⟩
          · rintro ⟨r, rfl⟩
            by_cases hrr : r = r₁
            · subst hrr; exact Or.inl (by simp)
            · exact Or.inr ⟨r, by simp [hrr]⟩
          · rintro (rfl | ⟨r, rfl⟩)
            · exact ⟨r₁, by simp⟩
            · by_cases hrr : r = r₁
              · subst hrr; exact ⟨r₂, by simp [hr12.symm, hia]⟩
              · exact ⟨r, by simp [hrr]⟩
        have hcard_i' : (Finset.univ.image i').card = (Finset.univ.image i).card + 1 := by
          rw [him_eq, Finset.card_insert_of_notMem hu_not]
        have hd' : q - (Finset.univ.image i').card ≤ d := by omega
        have h0 := hlie (Matrix.single (i r₁) u 1) (fun r ↦ Matrix.single (i' r) (j r) 1)
        rw [lieDerivMultilin_def] at h0
        have hcomm : ∀ r : Fin q,
            Matrix.single (i r₁) u (1 : ℂ) * Matrix.single (i' r) (j r) 1 -
              Matrix.single (i' r) (j r) 1 * Matrix.single (i r₁) u 1 =
            (if r = r₁ then Matrix.single (i r₁) (j r) 1 else 0) -
              (if j r = i r₁ then Matrix.single (i' r) u 1 else 0) := fun r ↦ by
          have hleft : Matrix.single (i r₁) u (1 : ℂ) * Matrix.single (i' r) (j r) 1 =
              if r = r₁ then Matrix.single (i r₁) (j r) 1 else 0 := by
            by_cases hrr : r = r₁
            · subst hrr; simp [i', Matrix.single_mul_single_same]
            · have hne : u ≠ i' r := Ne.symm (by simp [i', hrr, hu_i r])
              simp [hrr, single_mul_ne _ _ hne]
          have hright : Matrix.single (i' r) (j r) (1 : ℂ) * Matrix.single (i r₁) u 1 =
              if j r = i r₁ then Matrix.single (i' r) u 1 else 0 := by
            split_ifs with hja
            · rw [hja, Matrix.single_mul_single_same, mul_one]
            · exact single_mul_ne _ _ hja _ _
          rw [hleft, hright]
        have hterm_eq : ∀ r : Fin q,
            Ψ (Function.update (fun s ↦ Matrix.single (i' s) (j s) 1) r
              (Matrix.single (i r₁) u 1 * Matrix.single (i' r) (j r) 1 -
                Matrix.single (i' r) (j r) 1 * Matrix.single (i r₁) u 1)) =
            if r = r₁ then Ψ (fun s ↦ Matrix.single (i s) (j s) 1) else 0 := fun r ↦ by
          rw [hcomm r, show ∀ A B : Matrix (Fin N) (Fin N) ℂ, A - B = A + (-1 : ℂ) • B from
            fun A B ↦ by simp [sub_eq_add_neg], Ψ.map_update_add, Ψ.map_update_smul,
            RingHom.id_apply]
          have h2_zero : Ψ (Function.update (fun s ↦ Matrix.single (i' s) (j s) 1) r
              (if j r = i r₁ then Matrix.single (i' r) u 1 else 0)) = 0 := by
            split_ifs with hja
            · rw [show Function.update (fun s ↦ Matrix.single (i' s) (j s) (1 : ℂ)) r
                  (Matrix.single (i' r) u 1) =
                  fun s ↦ Matrix.single (i' s) (Function.update j r u s) 1 by
                ext s x y; by_cases hsr : s = r <;> simp [hsr]]
              exact ih i' (Function.update j r u) hd'
            · exact Ψ.map_coord_zero r (Function.update_self r 0 _)
          rw [h2_zero, smul_zero, add_zero]
          split_ifs with hrr
          · congr 1; ext s x y
            by_cases hs : s = r
            · subst hs; rw [Function.update_self, hrr]
            · rw [Function.update_of_ne hs]; simp [i', show s ≠ r₁ from hrr ▸ hs]
          · exact Ψ.map_coord_zero r (Function.update_self r 0 _)
        simp only [hterm_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
        exact h0
      · push Not at hw; obtain ⟨x, hx⟩ := hw; exact hweight i j x hx

private theorem altWedge_apply_zero_left {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {p q : ℕ} (α : E [⋀^Fin p]→ₗ[R] R) (β : E [⋀^Fin q]→ₗ[R] R) (g : F → E) (X : Fin (p + q) → F)
    (hα : ∀ Y : Fin p → F, α (fun t ↦ g (Y t)) = 0) :
    altWedge p q α β (fun r ↦ g (X r)) = 0 := by
  change (LinearMap.mul' R R) ((α.domCoprod β) ((fun r ↦ g (X r)) ∘ finSumFinEquiv)) = 0
  rw [AlternatingMap.domCoprod_apply, sum_apply, _root_.map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | h σ =>
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, Function.comp_apply, LinearMap.map_smul_of_tower,
    LinearMap.mul'_apply]
  rw [hα (fun t ↦ X (finSumFinEquiv (σ (Sum.inl t)))), zero_mul, smul_zero]

private theorem altWedge_apply_zero_right {R E F : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] {p q : ℕ} (α : E [⋀^Fin p]→ₗ[R] R) (β : E [⋀^Fin q]→ₗ[R] R) (g : F → E)
    (X : Fin (p + q) → F) (hβ : ∀ Y : Fin q → F, β (fun s ↦ g (Y s)) = 0) :
    altWedge p q α β (fun r ↦ g (X r)) = 0 := by
  change (LinearMap.mul' R R) ((α.domCoprod β) ((fun r ↦ g (X r)) ∘ finSumFinEquiv)) = 0
  rw [AlternatingMap.domCoprod_apply, sum_apply, _root_.map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | h σ =>
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, Function.comp_apply, LinearMap.map_smul_of_tower,
    LinearMap.mul'_apply]
  rw [hβ (fun s ↦ X (finSumFinEquiv (σ (Sum.inr s)))), mul_zero, smul_zero]

private theorem altWedge_hermCartan_scale {N p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (α₁ : Matrix (Fin N) (Fin N) ℂ [⋀^Fin p₂]→ₗ[ℂ] ℂ)
    (β₁ : Matrix (Fin N) (Fin N) ℂ [⋀^Fin q₂]→ₗ[ℂ] ℂ)
    (α₂ : hermCartanSpace N [⋀^Fin p₁]→ₗ[ℝ] ℝ) (β₂ : hermCartanSpace N [⋀^Fin q₁]→ₗ[ℝ] ℝ)
    (c₁ c₂ : ℂ)
    (hα : ∀ Y : Fin p₂ → hermCartanSpace N, α₁ (fun t ↦ (Y t).1) = c₁ * (α₂ (Y ∘ finCongr hp) : ℂ))
    (hβ : ∀ Y : Fin q₂ → hermCartanSpace N, β₁ (fun s ↦ (Y s).1) = c₂ * (β₂ (Y ∘ finCongr hq) : ℂ))
    (h_tot : p₁ + q₁ = p₂ + q₂) (X : Fin (p₂ + q₂) → hermCartanSpace N) :
    altWedge p₂ q₂ α₁ β₁ (fun r ↦ (X r).1) =
      (c₁ * c₂) * (altWedge p₁ q₁ α₂ β₂ (X ∘ finCongr h_tot) : ℂ) := by
  subst hp; subst hq
  rw [show X ∘ finCongr h_tot = X by ext r; simp]
  change (LinearMap.mul' ℂ ℂ) ((α₁.domCoprod β₁) ((fun r ↦ (X r).1) ∘ finSumFinEquiv)) =
    (c₁ * c₂) * (((LinearMap.mul' ℝ ℝ) ((α₂.domCoprod β₂) (X ∘ finSumFinEquiv)) : ℝ) : ℂ)
  rw [AlternatingMap.domCoprod_apply, AlternatingMap.domCoprod_apply, sum_apply, sum_apply,
    _root_.map_sum, _root_.map_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | h σ =>
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap, Function.comp_apply,
    LinearMap.map_smul_of_tower, LinearMap.mul'_apply]
  rw [hα (fun t ↦ X (finSumFinEquiv (σ (Sum.inl t)))),
    hβ (fun s ↦ X (finSumFinEquiv (σ (Sum.inr s))))]
  have hc1 : ((fun t ↦ X (finSumFinEquiv (σ (Sum.inl t)))) ∘ finCongr rfl) =
      fun t ↦ X (finSumFinEquiv (σ (Sum.inl t))) := rfl
  have hc2 : ((fun s ↦ X (finSumFinEquiv (σ (Sum.inr s)))) ∘ finCongr rfl) =
      fun s ↦ X (finSumFinEquiv (σ (Sum.inr s))) := rfl
  rw [hc1, hc2]
  simp only [Units.smul_def, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]; ring

private theorem alternatingTraceForm_eq_hermTraceSubspace {N j k : ℕ} (hj : 2 ≤ j)
    (hk : 2 * j - 1 = k) (Y : Fin k → hermCartanSpace N) :
    alternatingTraceForm ℂ N k (fun t ↦ (Y t).1) =
      Complex.I ^ (j - 1) * (hermTraceSubspace N j (Y ∘ finCongr hk) : ℂ) := by
  subst hk
  exact alternatingTraceForm_eq_I_pow_mul_borelHermitianPairing N (by omega) _ fun _ ↦ (Y _).2.1

private theorem altTraceWedge_hermCartan_mem_span (N : ℕ) :
    ∀ (L : List ℕ), (∀ k ∈ L, 1 ≤ k) → (∀ k ∈ L, k < N) →
      (∃ X : Fin (traceDegSum L) → hermCartanSpace N,
        altTraceWedge ℂ N L (fun r ↦ (X r).1) ≠ 0) →
      ∃ (c : ℂ) (J : List ℕ) (hJ : oddTraceDeg J = traceDegSum L),
        (∀ j ∈ J, 2 ≤ j ∧ j ≤ N) ∧
          ∀ X : Fin (traceDegSum L) → hermCartanSpace N,
            altTraceWedge ℂ N L (fun r ↦ (X r).1) =
              c * (hermTraceWedge N J (X ∘ finCongr hJ) : ℂ) := by
  intro L; induction L with
  | nil =>
    refine fun _ _ _ ↦ ⟨1, [], rfl, by simp, fun _ ↦ ?_⟩
    change (1 : ℂ) = (1 : ℂ) * ((1 : ℝ) : ℂ); norm_num
  | cons k rest ih =>
    intro hpos hlt ⟨X₀, hX₀⟩
    have hk1 : 1 ≤ k := hpos k List.mem_cons_self
    have hkN : k < N := hlt k List.mem_cons_self
    have hkeven_false : ¬ Even k := fun hev ↦ by
      obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hev; subst hm
      exact hX₀ (altWedge_apply_zero_left _ _ Subtype.val X₀ fun Y ↦
        congrArg (fun α ↦ α (fun t ↦ (Y t).1)) (alternatingTraceForm_even_eq_zero ℂ N (by omega)))
    have hk_ne_one : k ≠ 1 := fun h1 ↦ by
      subst h1; exact hX₀ (altWedge_apply_zero_left _ _ Subtype.val X₀ fun Y ↦
        alternatingTraceForm_one_eq_zero_of_trace_eq_zero (Y 0).2.2)
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hkeven_false
    let j : ℕ := m + 1
    have hj_deg : 2 * j - 1 = 2 * m + 1 := by omega
    have hj2 : 2 ≤ j ∧ j ≤ N := ⟨by omega, by omega⟩
    have hrest_nz : ∃ Y : Fin (traceDegSum rest) → hermCartanSpace N,
        altTraceWedge ℂ N rest (fun r ↦ (Y r).1) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hX₀ (altWedge_apply_zero_right _ _ Subtype.val X₀ hall)
    obtain ⟨c', J', hJ', hJ'_bnd, ih_eval⟩ := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)) hrest_nz
    have hJ_tot : oddTraceDeg (j :: J') = traceDegSum ((2 * m + 1) :: rest) := by
      simp [oddTraceDeg, traceDegSum, hj_deg, hJ']
    refine ⟨Complex.I ^ (j - 1) * c', j :: J', hJ_tot, fun x hx ↦ ?_, fun X ↦
      altWedge_hermCartan_scale hj_deg hJ' (alternatingTraceForm ℂ N (2 * m + 1))
        (altTraceWedge ℂ N rest) (hermTraceSubspace N j) (hermTraceWedge N J')
        (Complex.I ^ (j - 1)) c' (alternatingTraceForm_eq_hermTraceSubspace hj2.1 hj_deg)
        ih_eval hJ_tot X⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hj2
    · exact hJ'_bnd x hx'

private theorem traceDegSum_mem_le : ∀ {L : List ℕ} {k : ℕ}, k ∈ L → k ≤ traceDegSum L
  | _ :: _, _, List.Mem.head _ => Nat.le_add_right _ _
  | _ :: _, _, List.Mem.tail _ h => le_trans (traceDegSum_mem_le h) (Nat.le_add_left _ _)

private theorem alternatization_alternating_eq_factorial_smul {R E : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] {q : ℕ} (Φ : E [⋀^Fin q]→ₗ[R] R) :
    MultilinearMap.alternatization Φ.toMultilinearMap = (Nat.factorial q) • Φ := by
  simpa using AlternatingMap.coe_alternatization Φ

private theorem alternatization_smul {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {q : ℕ} (c : R) (M : (Fin q → E) →ₘₗ[R] R) :
    MultilinearMap.alternatization (c • M) = c • MultilinearMap.alternatization M := by
  ext v
  simp only [MultilinearMap.alternatization_def, sum_apply, smul_apply,
    MultilinearMap.domDomCongr_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ smul_comm _ _ _

/-- **Exhaustive Unitary Trace Generation in the Stable Range ($q < N$)**: every
$\mathrm{SU}(N)$-invariant alternating $q$-form on `hermCartanSpace N` with $q < N$ lies in
`unitaryTraceSpan N q`. -/
theorem unitaryInvSubmodule_eq_unitaryTraceSpan {N q : ℕ} (hq : q < N) :
    unitaryInvSubmodule N q = unitaryTraceSpan N q := by
  refine le_antisymm ?_ (unitaryTraceSpan_le_inv N q)
  intro ω hω
  let Φ : Matrix (Fin N) (Fin N) ℂ [⋀^Fin q]→ₗ[ℂ] ℂ := complexifyHermForm ω
  let i₀ : Fin q → Fin N := fun r ↦ ⟨r.1, lt_trans r.2 hq⟩
  have hi₀ : Function.Injective i₀ := fun a b h ↦ Fin.ext (by simpa [i₀] using congrArg Fin.val h)
  let c : Equiv.Perm (Fin q) → ℂ := fun σ ↦ Φ (fun r ↦ Matrix.single (i₀ r) (i₀ (σ r)) 1)
  let Ψ : (Fin q → Matrix (Fin N) (Fin N) ℂ) →ₘₗ[ℂ] ℂ :=
    Φ.toMultilinearMap - ∑ σ : Equiv.Perm (Fin q), c σ • permTraceForm ℂ N q σ
  have hΨ_lie : ∀ M Z, lieDerivMultilin M Ψ Z = 0 := fun M Z ↦ by
    rw [lieDerivMultilin_def]
    simp only [Ψ, sub_apply, sum_apply, smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
    have hΦ_lie : (∑ x : Fin q, Φ.toMultilinearMap (Function.update Z x (M * Z x - Z x * M))) = 0 :=
      lieDerivMultilin_complexify_eq_zero hω M Z
    rw [hΦ_lie, Finset.sum_comm]
    have hsum0 : (∑ x : Equiv.Perm (Fin q),
        ∑ y : Fin q, c x * permTraceForm ℂ N q x (Function.update Z y (M * Z y - Z y * M))) = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ by
        rw [← Finset.mul_sum]
        change c σ * lieDerivMultilin M (permTraceForm ℂ N q σ) Z = 0
        rw [lieDerivMultilin_permTraceForm_eq_zero, mul_zero]
    rw [hsum0, sub_zero]
  have hΨ_perm : ∀ (i : Fin q → Fin N), Function.Injective i → ∀ π : Equiv.Perm (Fin q),
      Ψ (fun r ↦ Matrix.single (i r) (i (π r)) 1) = 0 := by
    intro i hi π
    obtain ⟨g, hg_orth, hg_det, hg_act⟩ := exists_so_conj_injective hq hi hi₀
    let U : Matrix (Fin N) (Fin N) ℂ := g.map Complex.ofRealHom
    have hU_H : Uᴴ = gᵀ.map Complex.ofRealHom := by ext x y; simp [U]
    have hU_mem : U ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
      ⟨by rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hU_H,
            ← Matrix.map_mul, hg_orth, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)],
       by change U.det = 1
          rw [show U = Complex.ofRealHom.mapMatrix g from rfl, ← Complex.ofRealHom.map_det,
            hg_det, map_one]⟩
    have hU_act : ∀ r : Fin q,
        U * Matrix.single (i r) (i (π r)) (1 : ℂ) * Uᴴ = Matrix.single (i₀ r) (i₀ (π r)) 1 := by
      intro r
      have hreal := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.map Complex.ofRealHom)
        (hg_act r (π r))
      rw [Matrix.map_mul, Matrix.map_mul] at hreal
      have hmap_single : ∀ x y : Fin N,
          (Matrix.single x y (1 : ℝ)).map Complex.ofRealHom = Matrix.single x y (1 : ℂ) :=
        fun x y ↦ by ext u v; simp [Matrix.single_apply]
      simpa [U, hU_H, hmap_single] using hreal
    have hΦ_eq : Φ (fun r ↦ Matrix.single (i r) (i (π r)) 1) = c π := by
      rw [← complexifyHermForm_conj_unitary hω ⟨U, hU_mem⟩]; simp only [Φ, hU_act, c]
    simp only [Ψ, sub_apply, sum_apply, smul_apply, smul_eq_mul, permTraceForm_single_injective hi]
    have hsum_c : (∑ x : Equiv.Perm (Fin q), c x * if x = π then 1 else 0) = c π := by
      rw [Finset.sum_eq_single π]; · simp
      · intro x _ hx; simp [hx]
      · intro habs; exact False.elim (habs (Finset.mem_univ π))
    change Φ (fun r ↦ Matrix.single (i r) (i (π r)) 1) - _ = 0
    rw [hsum_c, hΦ_eq, sub_self]
  have hΦ_sum : Φ.toMultilinearMap = ∑ σ : Equiv.Perm (Fin q), c σ • permTraceForm ℂ N q σ :=
    sub_eq_zero.mp (MultilinearMap.ext (gl_invariant_eq_zero_of_perm_tuples hq Ψ hΨ_lie hΨ_perm))
  have halt_eq := congrArg MultilinearMap.alternatization hΦ_sum
  rw [alternatization_alternating_eq_factorial_smul Φ, _root_.map_sum] at halt_eq
  simp only [alternatization_smul] at halt_eq
  have hfac_ne : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hω_re : ∀ X : Fin q → hermCartanSpace N, ω X = (Nat.factorial q : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin q), ((c σ • MultilinearMap.alternatization (permTraceForm ℂ N q σ))
        (fun r ↦ (X r).1)).re := fun X ↦ by
    have h1 := congrArg (fun α : Matrix (Fin N) (Fin N) ℂ [⋀^Fin q]→ₗ[ℂ] ℂ ↦
      (α (fun r ↦ (X r).1)).re) halt_eq
    simp only [smul_apply, Φ, complexifyHermForm_coe, nsmul_eq_mul, sum_apply, Complex.re_sum] at h1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
    calc ω X = (Nat.factorial q : ℝ)⁻¹ * ((Nat.factorial q : ℝ) * ω X) := by
          rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
      _ = _ := by rw [h1]; rfl
  have hterm_mem : ∀ σ : Equiv.Perm (Fin q), ∃ η ∈ unitaryTraceSpan N q,
      ∀ X : Fin q → hermCartanSpace N,
        ((c σ • MultilinearMap.alternatization (permTraceForm ℂ N q σ)) (fun r ↦ (X r).1)).re =
          η X := fun σ ↦ by
    obtain ⟨L, hL_deg, ε, hL_pos, hL_eq⟩ := alternatization_permTraceForm_exists_wedge ℂ N q σ
    have hL_lt : ∀ k ∈ L, k < N := fun k hk ↦ lt_of_le_of_lt (hL_deg ▸ traceDegSum_mem_le hk) hq
    by_cases hnz : ∃ Y : Fin (traceDegSum L) → hermCartanSpace N,
        altTraceWedge ℂ N L (fun r ↦ (Y r).1) ≠ 0
    · obtain ⟨d, J, hJ_deg, hJ_bnd, hJ_eval⟩ :=
        altTraceWedge_hermCartan_mem_span N L hL_pos hL_lt hnz
      have hJq : oddTraceDeg J = q := hJ_deg.trans hL_deg
      let η : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ :=
        (c σ * ((ε : ℤ) : ℂ) * d).re • (hermTraceWedge N J).domDomCongr (finCongr hJq)
      refine ⟨η, Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, hJq, hJ_bnd, rfl⟩), fun X ↦ ?_⟩
      rw [hL_eq]; simp only [smul_apply, Units.smul_def, zsmul_eq_mul,
        AlternatingMap.domDomCongr_apply, smul_eq_mul]
      have hev : altTraceWedge ℂ N L (fun r ↦ (X (finCongr hL_deg r)).1) =
          d * (hermTraceWedge N J (X ∘ finCongr hJq) : ℂ) := by
        rw [← show ((X ∘ finCongr hL_deg) ∘ finCongr hJ_deg) = X ∘ finCongr hJq by ext r; simp]
        exact hJ_eval (X ∘ finCongr hL_deg)
      change (c σ * (((ε : ℤ) : ℂ) * altTraceWedge ℂ N L (fun r ↦ (X (finCongr hL_deg r)).1))).re =
        (c σ * ((ε : ℤ) : ℂ) * d).re * hermTraceWedge N J (X ∘ finCongr hJq)
      rw [hev, show c σ * (((ε : ℤ) : ℂ) * (d * (hermTraceWedge N J (X ∘ finCongr hJq) : ℂ))) =
        (c σ * ((ε : ℤ) : ℂ) * d) * (hermTraceWedge N J (X ∘ finCongr hJq) : ℂ) by ring]
      simp [Complex.mul_re]
    · push Not at hnz
      refine ⟨0, Submodule.zero_mem _, fun X ↦ ?_⟩
      rw [hL_eq]
      simp only [smul_apply, Units.smul_def, zsmul_eq_mul, AlternatingMap.domDomCongr_apply,
        smul_eq_mul]
      change (c σ * (((ε : ℤ) : ℂ) *
        altTraceWedge ℂ N L (fun r ↦ (X (finCongr hL_deg r)).1))).re = 0
      rw [show altTraceWedge ℂ N L (fun r ↦ (X (finCongr hL_deg r)).1) = 0 from
        hnz (X ∘ finCongr hL_deg), mul_zero, mul_zero, Complex.zero_re]
  choose η hη_mem hη_eval using hterm_mem
  rw [show ω = (Nat.factorial q : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin q), η σ by
    ext X; rw [hω_re X, smul_apply, sum_apply, smul_eq_mul]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ ↦ hη_eval σ X)]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ hη_mem σ)

/-- **Unitary Stable Even Decomposability**: for every $m \ge 1$ with $2m < N$, every
$\mathrm{SU}(N)$-invariant $(2m)$-form on `hermCartanSpace N` is decomposable. -/
theorem unitaryInvSubmodule_even_eq_decomp {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    unitaryInvSubmodule N (2 * m) = unitaryDecompSubmodule N (2 * m) := by
  refine le_antisymm ?_ (unitaryDecompSubmodule_le N (2 * m))
  rw [unitaryInvSubmodule_eq_unitaryTraceSpan hN, unitaryTraceSpan, Submodule.span_le]
  rintro _ ⟨L, hq, hL_bnd, rfl⟩
  match L with
  | [] => simp [oddTraceDeg] at hq; omega
  | [j] => have := (hL_bnd j List.mem_cons_self).1; simp [oddTraceDeg] at hq; omega
  | j₁ :: j₂ :: rest =>
    have hj₁ : 2 ≤ j₁ := (hL_bnd j₁ List.mem_cons_self).1
    have hj₂ : 2 ≤ j₂ := (hL_bnd j₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    refine Submodule.mem_iSup_of_mem (2 * j₁ - 1) (Submodule.mem_iSup_of_mem
      (oddTraceDeg (j₂ :: rest)) (Submodule.mem_iSup_of_mem (by omega)
        (Submodule.mem_iSup_of_mem (by simp [oddTraceDeg]; omega)
          (Submodule.mem_iSup_of_mem hq (Submodule.subset_span ?_)))))
    exact ⟨hermTraceSubspace N j₁, hermTraceSubspace_mem_inv N j₁,
      hermTraceWedge N (j₂ :: rest), hermTraceWedge_mem_inv N (j₂ :: rest), rfl⟩

/-- Primitive invariant submodule of $\mathrm{SU}(N)$-invariant $d$-forms modulo decomposable
invariants inside `(hermCartanSpace N [⋀^Fin d]→ₗ[ℝ] ℝ) ⧸ unitaryDecompSubmodule N d`. -/
@[expose]
def unitaryPrimQuot (N d : ℕ) :
    Submodule ℝ ((hermCartanSpace N [⋀^Fin d]→ₗ[ℝ] ℝ) ⧸ unitaryDecompSubmodule N d) :=
  (unitaryInvSubmodule N d).map (unitaryDecompSubmodule N d).mkQ

/-- In every positive even degree $2m < N$, `unitaryPrimQuot N (2 * m) = ⊥`. -/
theorem unitaryPrimQuot_even_eq_bot {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    unitaryPrimQuot N (2 * m) = ⊥ := by
  rw [unitaryPrimQuot, unitaryInvSubmodule_even_eq_decomp hm hN, eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot]; exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- In every positive even degree $2m < N$, `unitaryPrimQuot N (2 * m)` is a `Subsingleton`. -/
theorem subsingleton_unitaryPrimQuot_even {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    Subsingleton (unitaryPrimQuot N (2 * m)) := by
  rw [unitaryPrimQuot_even_eq_bot hm hN]; infer_instance

/-- In every positive even degree $2m < N$, `finrank ℝ (unitaryPrimQuot N (2 * m)) = 0`. -/
theorem finrank_unitaryPrimQuot_even {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    Module.finrank ℝ (unitaryPrimQuot N (2 * m)) = 0 := by
  have := subsingleton_unitaryPrimQuot_even hm hN; exact Module.finrank_zero_of_subsingleton

private theorem unitaryTraceSpan_eq_bot_of_two_or_four {N q : ℕ} (hq : q = 2 ∨ q = 4) :
    unitaryTraceSpan N q = ⊥ := by
  rw [unitaryTraceSpan, Submodule.span_eq_bot]; rintro _ ⟨L, hLq, hL_bnd, rfl⟩
  match L with
  | [] => simp [oddTraceDeg] at hLq; omega
  | [j] => have := (hL_bnd j List.mem_cons_self).1; simp [oddTraceDeg] at hLq; omega
  | j₁ :: j₂ :: _ =>
    have := (hL_bnd j₁ List.mem_cons_self).1
    have := (hL_bnd j₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    simp [oddTraceDeg] at hLq; omega

/-- In degree $2$ ($2 < N$), `unitaryInvSubmodule N 2 = ⊥`. -/
theorem unitaryInvSubmodule_two_eq_bot {N : ℕ} (hN : 2 < N) : unitaryInvSubmodule N 2 = ⊥ := by
  rw [unitaryInvSubmodule_eq_unitaryTraceSpan hN]
  exact unitaryTraceSpan_eq_bot_of_two_or_four (Or.inl rfl)

/-- In degree $4$ ($4 < N$), `unitaryInvSubmodule N 4 = ⊥`. -/
theorem unitaryInvSubmodule_four_eq_bot {N : ℕ} (hN : 4 < N) : unitaryInvSubmodule N 4 = ⊥ := by
  rw [unitaryInvSubmodule_eq_unitaryTraceSpan hN]
  exact unitaryTraceSpan_eq_bot_of_two_or_four (Or.inr rfl)

/-- Odd-degree nonvanishing witness: for all $N \ge 2$, `unitaryInvSubmodule N 3 ≠ ⊥`. -/
theorem unitaryInvSubmodule_three_ne_bot {N : ℕ} (hN : 2 ≤ N) : unitaryInvSubmodule N 3 ≠ ⊥ := by
  intro hbot
  obtain ⟨X, hX_mem, hX_ne⟩ := exists_traceless_hermitian_borelHermitianPairing_two_ne_zero hN
  have hmem : hermTraceSubspace N 2 ∈ unitaryInvSubmodule N 3 := hermTraceSubspace_mem_inv N 2
  rw [hbot, Submodule.mem_bot] at hmem
  exact hX_ne (congrArg (fun ω : hermCartanSpace N [⋀^Fin 3]→ₗ[ℝ] ℝ ↦
    ω (fun r ↦ ⟨X r, hX_mem r⟩)) hmem)

end UnitaryExteriorRank

/-! ### 3. Orthogonal Trace Span and Rank-$2$ Sharpness on $\mathfrak{p}_{\mathbb{R}}$ -/

section OrthogExteriorRank

/-- Total topological degree $\sum_{\ell} (4 m_\ell + 1)$ of a list of real trace weights. -/
@[expose]
def realTraceDeg : List ℕ → ℕ
  | [] => 0
  | m :: rest => (4 * m + 1) + realTraceDeg rest

/-- Iterated exterior wedge $\omega_{N, 4 m_1 + 1} \wedge \dots \wedge \omega_{N, 4 m_s + 1}$ on
`compactDualCartanSubmodule N`. -/
@[expose]
def realTraceWedge (N : ℕ) :
    (L : List ℕ) → compactDualCartanSubmodule N [⋀^Fin (realTraceDeg L)]→ₗ[ℝ] ℝ
  | [] => AlternatingMap.constOfIsEmpty ℝ (compactDualCartanSubmodule N) (Fin 0) 1
  | m :: rest => altWedge (4 * m + 1) (realTraceDeg rest) (realTraceSubspace N (4 * m + 1))
      (realTraceWedge N rest)

/-- Every `realTraceWedge N L` is $\mathrm{SO}(N)$-invariant. -/
theorem realTraceWedge_mem_inv (N : ℕ) (L : List ℕ) :
    realTraceWedge N L ∈ weylUnitaryInvRealSubmodule N (realTraceDeg L) := by
  induction L with
  | nil => intro _ _ _; ext _; rfl
  | cons m rest ih =>
    exact mem_weylUnitaryInvRealSubmodule_altWedge (realTraceSubspace_mem_inv N (4 * m + 1)) ih

/-- $\mathbb{R}$-submodule of alternating $q$-forms on `compactDualCartanSubmodule N` spanned by
exterior wedge products of real odd trace forms $\omega_{N, 4m+1}$ ($m \ge 1$, $4m + 1 \le N$). -/
@[expose]
def orthogTraceSpan (N q : ℕ) : Submodule ℝ (compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ) :=
  Submodule.span ℝ
    {ω | ∃ (L : List ℕ) (hq : realTraceDeg L = q),
      (∀ m ∈ L, 1 ≤ m ∧ 4 * m + 1 ≤ N) ∧ ω = (realTraceWedge N L).domDomCongr (finCongr hq)}

/-- `orthogTraceSpan N q` lies inside `weylUnitaryInvRealSubmodule N q`. -/
theorem orthogTraceSpan_le_inv (N q : ℕ) :
    orthogTraceSpan N q ≤ weylUnitaryInvRealSubmodule N q := by
  rw [orthogTraceSpan, Submodule.span_le]
  rintro _ ⟨L, hq, _, rfl⟩ k hk hdet
  ext X; exact AlternatingMap.congr_fun (realTraceWedge_mem_inv N L k hk hdet) (X ∘ finCongr hq)

private theorem altWedge_realCartan_scale {N p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (β₁ : Matrix (Fin N) (Fin N) ℝ [⋀^Fin q₂]→ₗ[ℝ] ℝ)
    (β₂ : compactDualCartanSubmodule N [⋀^Fin q₁]→ₗ[ℝ] ℝ)
    (hβ : ∀ Y : Fin q₂ → compactDualCartanSubmodule N, β₁ (fun s ↦ (Y s).1) = β₂ (Y ∘ finCongr hq))
    (h_tot : p₁ + q₁ = p₂ + q₂) (X : Fin (p₂ + q₂) → compactDualCartanSubmodule N) :
    altWedge p₂ q₂ (alternatingTraceForm ℝ N p₂) β₁ (fun r ↦ (X r).1) =
      altWedge p₁ q₁ (realTraceSubspace N p₁) β₂ (X ∘ finCongr h_tot) := by
  subst hp; subst hq
  rw [show X ∘ finCongr h_tot = X by ext r; simp]
  change (LinearMap.mul' ℝ ℝ) (((alternatingTraceForm ℝ N p₁).domCoprod β₁)
      ((fun r ↦ (X r).1) ∘ finSumFinEquiv)) =
    (LinearMap.mul' ℝ ℝ) (((realTraceSubspace N p₁).domCoprod β₂) (X ∘ finSumFinEquiv))
  rw [AlternatingMap.domCoprod_apply, AlternatingMap.domCoprod_apply, sum_apply, sum_apply,
    _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | h σ =>
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap, Function.comp_apply,
    LinearMap.map_smul_of_tower, LinearMap.mul'_apply]
  rw [hβ (fun s ↦ X (finSumFinEquiv (σ (Sum.inr s))))]; rfl

private theorem altTraceWedge_realCartan_mem_span (N : ℕ) :
    ∀ (L : List ℕ), (∀ k ∈ L, 1 ≤ k) → (∀ k ∈ L, k ≤ N) →
      (∃ X : Fin (traceDegSum L) → compactDualCartanSubmodule N,
        altTraceWedge ℝ N L (fun r ↦ (X r).1) ≠ 0) →
      ∃ (M : List ℕ) (hM : realTraceDeg M = traceDegSum L),
        (∀ m ∈ M, 1 ≤ m ∧ 4 * m + 1 ≤ N) ∧
          ∀ X : Fin (traceDegSum L) → compactDualCartanSubmodule N,
            altTraceWedge ℝ N L (fun r ↦ (X r).1) = realTraceWedge N M (X ∘ finCongr hM) := by
  intro L; induction L with
  | nil => exact fun _ _ _ ↦ ⟨[], rfl, by simp, fun _ ↦ rfl⟩
  | cons k rest ih =>
    intro hpos hle ⟨X₀, hX₀⟩
    have hk1 : 1 ≤ k := hpos k List.mem_cons_self
    have hkN : k ≤ N := hle k List.mem_cons_self
    have hkeven_false : ¬ Even k := fun hev ↦ by
      obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hev; subst hm
      exact hX₀ (altWedge_apply_zero_left _ _ Subtype.val X₀ fun Y ↦
        congrArg (fun α ↦ α (fun t ↦ (Y t).1)) (alternatingTraceForm_even_eq_zero ℝ N (by omega)))
    have hk_ne_one : k ≠ 1 := fun h1 ↦ by
      subst h1; exact hX₀ (altWedge_apply_zero_left _ _ Subtype.val X₀ fun Y ↦
        alternatingTraceForm_one_eq_zero_of_trace_eq_zero (Y 0).2.2)
    obtain ⟨u, rfl⟩ := Nat.not_even_iff_odd.mp hkeven_false
    have hu_odd : ¬ Even (u + 1) := fun hev ↦ by
      have hk_eq : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
      refine hX₀ (altWedge_apply_zero_left _ _ Subtype.val X₀ fun Y ↦ ?_)
      have h0 := alternatingTraceForm_eq_zero_of_even_of_isSymm N (by omega) hev
        (fun t ↦ (Y (finCongr hk_eq t)).1) fun t ↦ (Y (finCongr hk_eq t)).2.1
      have hc : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (Z : Fin d₂ → Matrix (Fin N) (Fin N) ℝ),
          alternatingTraceForm ℝ N d₁ (Z ∘ finCongr hd) = alternatingTraceForm ℝ N d₂ Z := by
        rintro _ _ rfl _; rfl
      rw [← hc hk_eq (fun t ↦ (Y t).1)]; exact h0
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hu_odd
    have hk4 : 4 * m + 1 = 2 * u + 1 := by omega
    have hrest_nz : ∃ Y : Fin (traceDegSum rest) → compactDualCartanSubmodule N,
        altTraceWedge ℝ N rest (fun r ↦ (Y r).1) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hX₀ (altWedge_apply_zero_right _ _ Subtype.val X₀ hall)
    obtain ⟨M', hM', hM'_bnd, ih_eval⟩ := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)) hrest_nz
    have hM_tot : realTraceDeg (m :: M') = traceDegSum ((2 * u + 1) :: rest) := by
      simp [realTraceDeg, traceDegSum, hk4, hM']
    refine ⟨m :: M', hM_tot, fun x hx ↦ ?_, fun X ↦
      altWedge_realCartan_scale hk4 hM' (altTraceWedge ℝ N rest) (realTraceWedge N M') ih_eval
        hM_tot X⟩
    exact (List.mem_cons.mp hx).elim (fun h ↦ by subst h; omega) (hM'_bnd x)

/-- **Real Cartan Parity Collapse of Permutation Contractions**: for every $q \le N$ and every
$\sigma \in \mathfrak{S}_q$, restricting `MultilinearMap.alternatization (permTraceForm ℝ N q σ)`
to `compactDualCartanSubmodule N` lands in `orthogTraceSpan N q`. -/
theorem alternatization_permTraceForm_mem_orthogTraceSpan {N q : ℕ} (hq : q ≤ N)
    (σ : Equiv.Perm (Fin q)) :
    (MultilinearMap.alternatization (permTraceForm ℝ N q σ)).compLinearMap
      (compactDualCartanSubmodule N).subtype ∈ orthogTraceSpan N q := by
  obtain ⟨L, hL_deg, ε, hL_pos, hL_eq⟩ := alternatization_permTraceForm_exists_wedge ℝ N q σ
  have hL_le : ∀ k ∈ L, k ≤ N := fun k hk ↦ (hL_deg ▸ traceDegSum_mem_le hk).trans hq
  by_cases hnz : ∃ Y : Fin (traceDegSum L) → compactDualCartanSubmodule N,
      altTraceWedge ℝ N L (fun r ↦ (Y r).1) ≠ 0
  · obtain ⟨M, hM_deg, hM_bnd, hM_eval⟩ := altTraceWedge_realCartan_mem_span N L hL_pos hL_le hnz
    have hMq : realTraceDeg M = q := hM_deg.trans hL_deg
    rw [show (MultilinearMap.alternatization (permTraceForm ℝ N q σ)).compLinearMap
          (compactDualCartanSubmodule N).subtype =
        ((ε : ℤ) : ℝ) • (realTraceWedge N M).domDomCongr (finCongr hMq) by
      ext X; rw [AlternatingMap.compLinearMap_apply, hL_eq]
      simp only [smul_apply, AlternatingMap.domDomCongr_apply, Units.smul_def, zsmul_eq_mul,
        smul_eq_mul]
      have hc : ((X ∘ finCongr hL_deg) ∘ finCongr hM_deg) = X ∘ finCongr hMq := by ext r; simp
      rw [← hc, ← hM_eval (X ∘ finCongr hL_deg)]; rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, hMq, hM_bnd, rfl⟩)
  · push Not at hnz
    rw [show (MultilinearMap.alternatization (permTraceForm ℝ N q σ)).compLinearMap
        (compactDualCartanSubmodule N).subtype = 0 by
      ext X; rw [AlternatingMap.compLinearMap_apply, hL_eq]
      simp only [smul_apply, AlternatingMap.domDomCongr_apply]
      change ε • altTraceWedge ℝ N L (fun r ↦ (X (finCongr hL_deg r)).1) = 0
      rw [show altTraceWedge ℝ N L (fun r ↦ (X (finCongr hL_deg r)).1) = 0 from
        hnz (X ∘ finCongr hL_deg), smul_zero]]
    exact Submodule.zero_mem _

/-- Every positive even degree $2m$ ($m \ge 1$) of `orthogTraceSpan N (2 * m)` lies inside the
decomposable invariant submodule `orthogDecompSubmodule N (2 * m)`. -/
theorem orthogTraceSpan_even_le_decomp {N m : ℕ} (hm : 1 ≤ m) :
    orthogTraceSpan N (2 * m) ≤ orthogDecompSubmodule N (2 * m) := by
  rw [orthogTraceSpan, Submodule.span_le]; rintro _ ⟨L, hq, hL_bnd, rfl⟩
  match L with
  | [] | [_] => simp [realTraceDeg] at hq; omega
  | u₁ :: u₂ :: rest =>
    have hu₁ : 1 ≤ u₁ := (hL_bnd u₁ List.mem_cons_self).1
    have hu₂ : 1 ≤ u₂ := (hL_bnd u₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    refine Submodule.mem_iSup_of_mem (4 * u₁ + 1) (Submodule.mem_iSup_of_mem
      (realTraceDeg (u₂ :: rest)) (Submodule.mem_iSup_of_mem (by omega)
        (Submodule.mem_iSup_of_mem (by simp [realTraceDeg]; omega)
          (Submodule.mem_iSup_of_mem hq (Submodule.subset_span ?_)))))
    exact ⟨realTraceSubspace N (4 * u₁ + 1), realTraceSubspace_mem_inv N (4 * u₁ + 1),
      realTraceWedge N (u₂ :: rest), realTraceWedge_mem_inv N (u₂ :: rest), rfl⟩

/-- Every positive even degree $2m < 10$ ($2m \in \{2, 4, 6, 8\}$) of `orthogTraceSpan` vanishes. -/
theorem orthogTraceSpan_even_eq_bot_of_lt_ten {N m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    orthogTraceSpan N (2 * m) = ⊥ := by
  rw [orthogTraceSpan, Submodule.span_eq_bot]; rintro _ ⟨L, hq, hL_bnd, rfl⟩
  exfalso
  match L with
  | [] | [_] => simp [realTraceDeg] at hq; omega
  | u₁ :: u₂ :: _ =>
    have := (hL_bnd u₁ List.mem_cons_self).1
    have := (hL_bnd u₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    simp [realTraceDeg] at hq; omega

private theorem pullSymmCartan_conj_so {N q : ℕ}
    {ω : compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ}
    (hω : ω ∈ weylUnitaryInvRealSubmodule N q) {k : Matrix (Fin N) (Fin N) ℝ}
    (hk : k * kᵀ = 1) (hdet : k.det = 1) (A : Fin q → Matrix (Fin N) (Fin N) ℝ) :
    (ω.compLinearMap (symmCartanProj N)) (fun r ↦ k * A r * kᵀ) =
      (ω.compLinearMap (symmCartanProj N)) A := by
  simp only [AlternatingMap.compLinearMap_apply, symmCartanProj_conj_orthog hk]
  exact AlternatingMap.congr_fun (hω k hk hdet) (fun r ↦ symmCartanProj N (A r))

/-- **Unconditional Degree-$1$ Orthogonal Invariant Vanishing**: for all $N \ge 2$,
`weylUnitaryInvRealSubmodule N 1 = ⊥`. -/
theorem weylUnitaryInvRealSubmodule_one_eq_bot {N : ℕ} (hN : 2 ≤ N) :
    weylUnitaryInvRealSubmodule N 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ω hω
  let ωPull := ω.compLinearMap (symmCartanProj N)
  let z0 : Fin 1 → Matrix (Fin N) (Fin N) ℝ := 0
  have hup : ∀ M : Matrix (Fin N) (Fin N) ℝ, (fun _ : Fin 1 ↦ M) = Function.update z0 0 M :=
    fun M ↦ by ext i; rw [Fin.eq_zero i]; simp
  let ψ : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ωPull (fun _ ↦ M)
      map_add' := fun M₁ M₂ ↦ by rw [hup (M₁ + M₂), ωPull.map_update_add, ← hup M₁, ← hup M₂]
      map_smul' := fun c M ↦ by
        rw [hup (c • M), ωPull.map_update_smul, ← hup M, RingHom.id_apply] }
  have hlie : ∀ {a b : Fin N}, a ≠ b → ∀ M,
      ψ ((Matrix.single a b 1 - Matrix.single b a 1) * M -
        M * (Matrix.single a b 1 - Matrix.single b a 1)) = 0 := fun {a b} hab M ↦ by
    have h0 := lieDerivMultilin_orthog_eq_zero ωPull.toMultilinearMap
      (fun _ hk hdet A ↦ pullSymmCartan_conj_so hω hk hdet A) hab (fun _ ↦ M)
    rw [lieDerivMultilin_def, Fin.sum_univ_one] at h0
    let K := Matrix.single a b (1 : ℝ) - Matrix.single b a 1
    have hfn : Function.update (fun _ : Fin 1 ↦ M) 0 (K * M - M * K) = fun _ ↦ K * M - M * K := by
      ext i; rw [Fin.eq_zero i]; simp
    change ωPull (Function.update (fun _ ↦ M) 0 (K * M - M * K)) = 0 at h0
    rw [hfn] at h0; exact h0
  have hoff : ∀ {a b : Fin N}, a ≠ b → ψ (Matrix.single a b 1) = 0 := fun {a b} hab ↦ by
    have h0 := hlie hab (Matrix.single b b 1)
    rw [show (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) * Matrix.single b b 1 -
        Matrix.single b b 1 * (Matrix.single a b 1 - Matrix.single b a 1) =
        Matrix.single a b 1 + Matrix.single b a 1 by
      simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, one_mul,
        single_mul_ne _ _ hab, single_mul_ne _ _ (Ne.symm hab)]; abel, map_add] at h0
    have htr : ψ (Matrix.single b a 1) = ψ (Matrix.single a b 1) := by
      change ω (fun _ ↦ symmCartanProj N (Matrix.single b a 1)) =
        ω (fun _ ↦ symmCartanProj N (Matrix.single a b 1))
      rw [show Matrix.single b a (1 : ℝ) = (Matrix.single a b 1)ᵀ by simp, symmCartanProj_transpose]
    linarith
  have hdiag_eq : ∀ a b : Fin N, ψ (Matrix.single a a 1) = ψ (Matrix.single b b 1) := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rfl
    · have h0 := hlie hab (Matrix.single a b 1)
      rw [show (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) * Matrix.single a b 1 -
          Matrix.single a b 1 * (Matrix.single a b 1 - Matrix.single b a 1) =
          Matrix.single a a 1 - Matrix.single b b 1 by
        simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, one_mul,
          single_mul_ne _ _ (Ne.symm hab)]; abel, map_sub] at h0
      linarith
  have hdiag : ∀ a : Fin N, ψ (Matrix.single a a 1) = 0 := fun a ↦ by
    have hone : (1 : Matrix (Fin N) (Fin N) ℝ) = ∑ x : Fin N, Matrix.single x x 1 := by
      ext u v; rw [Matrix.sum_apply, Matrix.one_apply, Finset.sum_eq_single u]
      · by_cases huv : u = v <;> simp [huv]
      · intro x _ hxu; simp [hxu]
      · intro habs; exact False.elim (habs (Finset.mem_univ u))
    have hψ1 : ψ 1 = 0 := by
      change ω (fun _ ↦ symmCartanProj N 1) = 0
      rw [symmCartanProj_one]; exact ω.map_coord_zero 0 rfl
    rw [hone, _root_.map_sum, Finset.sum_congr rfl (fun x _ ↦ hdiag_eq x a), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hψ1
    exact (mul_eq_zero.mp hψ1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have h0_all := multilin_eq_zero_of_single ωPull.toMultilinearMap fun idx ↦ by
    rw [show (fun r : Fin 1 ↦ Matrix.single (idx r).1 (idx r).2 (1 : ℝ)) =
      fun _ ↦ Matrix.single (idx 0).1 (idx 0).2 1 by ext r; rw [Fin.eq_zero r]]
    by_cases h : (idx 0).1 = (idx 0).2
    · change ψ (Matrix.single (idx 0).1 (idx 0).2 1) = 0; rw [h]; exact hdiag _
    · exact hoff h
  ext X
  calc ω X = ωPull (fun r ↦ (X r).1) :=
        congrArg ω (funext fun r ↦ (symmCartanProj_coe (X r)).symm)
    _ = 0 := h0_all _

/-- **Rank-$2$ Sharpness ($2m = N = 2$)**: at $N = 2$, the $\mathrm{SO}(2)$-invariant Euler $2$-form
on `compactDualCartanSubmodule 2` is non-decomposable. -/
theorem weylUnitaryInvRealSubmodule_two_ne_decomp :
    weylUnitaryInvRealSubmodule 2 2 ≠ orthogDecompSubmodule 2 2 := by
  intro heq
  have hdecomp_bot : orthogDecompSubmodule 2 2 = ⊥ := by
    rw [orthogDecompSubmodule_def, iSup_eq_bot]; intro p; rw [iSup_eq_bot]; intro q
    rw [iSup_eq_bot]; intro hp; rw [iSup_eq_bot]; intro hq; rw [iSup_eq_bot]; intro hpq
    rw [Submodule.span_eq_bot]; rintro _ ⟨α, hα, β, _, rfl⟩
    obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 1 := by omega
    rw [weylUnitaryInvRealSubmodule_one_eq_bot (by decide), Submodule.mem_bot] at hα
    subst hα; ext X
    exact altWedge_apply_zero_left (0 : compactDualCartanSubmodule 2 [⋀^Fin 1]→ₗ[ℝ] ℝ) β id X
      fun _ ↦ rfl
  let e0 : compactDualCartanSubmodule 2 [⋀^Fin 2]→ₗ[ℝ] ℝ := weylUnitaryEulerTwoFormReal.1
  have hmem : e0 ∈ weylUnitaryInvRealSubmodule 2 2 := weylUnitaryEulerTwoFormReal.2
  rw [heq, hdecomp_bot, Submodule.mem_bot] at hmem
  exact weylUnitaryEulerTwoFormReal_ne_zero (Subtype.ext hmem)

/-- Odd-degree-$5$ nonvanishing witness on $\mathfrak{p}_{\mathbb{R}}(N)$: for all $N \ge 3$,
`weylUnitaryInvRealSubmodule N 5 ≠ ⊥`. -/
theorem weylUnitaryInvRealSubmodule_five_ne_bot {N : ℕ} (hN : 3 ≤ N) :
    weylUnitaryInvRealSubmodule N 5 ≠ ⊥ := by
  intro hbot
  obtain ⟨X, hX_mem, hX_ne⟩ := exists_traceless_symm_alternatingTraceForm_five_ne_zero_of_le hN
  have hmem := realTraceSubspace_mem_inv N 5
  rw [hbot, Submodule.mem_bot] at hmem
  let X' : Fin 5 → compactDualCartanSubmodule N := fun r ↦
    ⟨X r, by rw [mem_compactDualCartanSubmodule_iff]; exact ⟨(hX_mem r).1.eq, (hX_mem r).2⟩⟩
  have hev : realTraceSubspace N 5 X' = 0 := by rw [hmem]; rfl
  rw [realTraceSubspace_apply, show (fun i ↦ (X' i).1) = X from rfl] at hev
  exact hX_ne hev

end OrthogExteriorRank

/-! ### 4. Multi-Place Archimedean Exterior Hopf Algebra Primitives -/

section ArchimedeanHopfPrimitives

/-- Multi-place rational Borel primitive generator space at weight $j \in \mathbb{N}$ over $F$. -/
abbrev archPlaceGen (F : Type*) [Field F] (j : ℕ) : Type _ := BorelActivePlace F j → ℚ

/-- **Multi-Place Even-Degree Primitive Vanishing**: for $i \ge 2$, the rational primitive slice in
positive even topological degree $2i - 2$ vanishes identically. -/
theorem oddGenPrimitiveSlice_archPlaceGen_even_eq_bot (F : Type*) [Field F] {i : ℕ} (hi : 2 ≤ i) :
    oddGenPrimitiveSlice ℚ (archPlaceGen F) (2 * i - 2) = ⊥ := by
  rw [show 2 * i - 2 = 2 * (i - 1) by omega]; exact oddGenPrimitiveSlice_even_eq_bot ℚ _ (i - 1)

/-- For $i \ge 2$, `finrank ℚ` of the degree-$(2i - 2)$ rational primitive slice over $F$ is $0$. -/
theorem finrank_archPlaceGen_prim_even (F : Type*) [Field F] {i : ℕ} (hi : 2 ≤ i) :
    Module.finrank ℚ (oddGenPrimitiveSlice ℚ (archPlaceGen F) (2 * i - 2)) = 0 := by
  rw [show 2 * i - 2 = 2 * (i - 1) by omega]; exact finrank_oddGenPrimitiveSlice_even ℚ _ (i - 1)

/-- At even weights $i \ge 2$, the degree-$(2i - 1)$ rational primitive slice has rank $r_2$. -/
theorem finrank_archPlaceGen_prim_odd_of_even (F : Type*) [Field F] [NumberField F] {i : ℕ}
    (hi : 2 ≤ i) (heven : Even i) :
    Module.finrank ℚ (oddGenPrimitiveSlice ℚ (archPlaceGen F) (2 * i - 1)) =
      NumberField.InfinitePlace.nrComplexPlaces F := by
  rw [finrank_oddGenPrimitiveSlice_odd ℚ (archPlaceGen F) hi, Module.finrank_pi,
    borelActivePlace_card_of_even F hi heven]

/-- Odd weights $i \ge 2$: degree-$(2i - 1)$ rational primitive slice has rank $r_1 + r_2$. -/
theorem finrank_archPlaceGen_prim_odd_of_odd (F : Type*) [Field F] [NumberField F] {i : ℕ}
    (hi : 2 ≤ i) (hodd : Odd i) :
    Module.finrank ℚ (oddGenPrimitiveSlice ℚ (archPlaceGen F) (2 * i - 1)) =
      NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F := by
  rw [finrank_oddGenPrimitiveSlice_odd ℚ (archPlaceGen F) hi, Module.finrank_pi,
    borelActivePlace_card_of_odd F hi hodd]

end ArchimedeanHopfPrimitives

end PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
