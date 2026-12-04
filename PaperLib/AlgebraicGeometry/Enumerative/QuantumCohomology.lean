module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree

/-!
# Genus-Zero `ψ`-Classes, Virtual Dimensions, and WDVV Quantum Products

This module develops virtual dimension numerics for prestable maps, Witten's genus-zero `ψ`-class
multinomial calculus on $\overline{\mathcal{M}}_{0, n}$ with its string and dilaton recursions, and
associative Frobenius quantum multiplication governed by the Witten–Dijkgraaf–Verlinde–Verlinde
(WDVV) equations over arbitrary commutative rings:

* **Stable-map virtual dimension and prestable projective invariants**:
  `AlgebraicGeometry.stableMapVirtualDim` and
  `TauCeti.AlgebraicGeometry.PrestableMap.projectiveVirtualDim`, invariant under prestable-map
  isomorphisms and base-field extensions.
* **Genus-zero `ψ`-class intersection numbers, string/dilaton equations, and uniqueness**:
  `AlgebraicGeometry.genusZeroPsiIntegral`, `AlgebraicGeometry.genusZeroPsiIntegral_cons_zero`,
  `AlgebraicGeometry.genusZeroPsiIntegral_cons_one`, and recursive uniqueness
  `AlgebraicGeometry.eq_cast_genusZeroPsiIntegral_of_string`.
* **Quantum multiplication and algebraic WDVV associativity equivalence**:
  `AlgebraicGeometry.tensorQuantumMul`, `AlgebraicGeometry.SatisfiesTensorWDVV`,
  `AlgebraicGeometry.tensorQuantumMul_assoc_iff_satisfiesTensorWDVV`, and nontrivial positive and
  negative witnesses on `Fin 3 → R`.

## Main declarations

* `AlgebraicGeometry.stableMapVirtualDim`,
  `TauCeti.AlgebraicGeometry.PrestableMap.projectiveVirtualDim`,
  `TauCeti.AlgebraicGeometry.PrestableMap.projectiveVirtualDim_eq_of_iso`,
  `TauCeti.AlgebraicGeometry.PrestableMap.projectiveVirtualDim_pullback`.
* `AlgebraicGeometry.genusZeroPsiIntegral`,
  `AlgebraicGeometry.prod_factorial_mul_genusZeroPsiIntegral`,
  `AlgebraicGeometry.genusZeroPsiIntegral_comp_perm`,
  `AlgebraicGeometry.genusZeroPsiIntegral_cons_zero`,
  `AlgebraicGeometry.genusZeroPsiIntegral_cons_one`,
  `AlgebraicGeometry.eq_cast_genusZeroPsiIntegral_of_string`.
* `AlgebraicGeometry.tensorQuantumMul`, `AlgebraicGeometry.SatisfiesTensorWDVV`,
  `AlgebraicGeometry.tensorQuantumMul_comm`, `AlgebraicGeometry.tensorQuantumMul_single_zero_left`,
  `AlgebraicGeometry.tensorQuantumMul_assoc_iff_satisfiesTensorWDVV`,
  `AlgebraicGeometry.tensorQuantumMul_assoc_iff_satisfiesTensorWDVV_of_isUnit_det`,
  `AlgebraicGeometry.exists_satisfiesTensorWDVV_fin_three`,
  `AlgebraicGeometry.exists_not_satisfiesTensorWDVV_fin_three`.
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-! ### Stable-map virtual dimension -/

/-- Expected virtual dimension `(r - 3)(1 - g) + c₁(β) + n` of the moduli stack of `n`-pointed
genus-`g` stable maps to a smooth target of dimension `r` with anticanonical pairing `c1Beta`. -/
def stableMapVirtualDim (r g c1Beta : ℤ) (n : ℕ) : ℤ :=
  (r - 3) * (1 - g) + c1Beta + (n : ℤ)

/-- Unfolding equation for `stableMapVirtualDim`. -/
theorem stableMapVirtualDim_def (r g c1Beta : ℤ) (n : ℕ) :
    stableMapVirtualDim r g c1Beta n = (r - 3) * (1 - g) + c1Beta + (n : ℤ) :=
  rfl

/-- Specialization of `stableMapVirtualDim` to genus `g = 0`. -/
@[simp, grind =]
theorem stableMapVirtualDim_genus_zero (r c1Beta : ℤ) (n : ℕ) :
    stableMapVirtualDim r 0 c1Beta n = r - 3 + c1Beta + (n : ℤ) := by
  simp [stableMapVirtualDim]

/-- Specialization of `stableMapVirtualDim` to Calabi–Yau target dimension `r = 3`. -/
@[simp, grind =]
theorem stableMapVirtualDim_three (g c1Beta : ℤ) (n : ℕ) :
    stableMapVirtualDim 3 g c1Beta n = c1Beta + (n : ℤ) := by
  simp [stableMapVirtualDim]

/-- Expected virtual dimension `3d - 1` of unpointed genus-zero degree-`d` maps to `ℙ²`. -/
@[grind =]
theorem stableMapVirtualDim_plane_genus_zero_unpointed (d : ℤ) :
    stableMapVirtualDim 2 0 (3 * d) 0 = 3 * d - 1 := by
  rw [stableMapVirtualDim_def]
  ring

end AlgebraicGeometry

/-! ### Projective virtual dimension of prestable maps -/

namespace TauCeti.AlgebraicGeometry.PrestableMap

universe u

section ProjectiveVirtualDim

variable (K : Type u) [Field K] {V W : _root_.AlgebraicGeometry.Scheme.{u}}
  {q : V ⟶ _root_.AlgebraicGeometry.Spec (.of K)} {n : ℕ} (F : PrestableMap q n)

/-- Expected virtual dimension of `n`-pointed genus-`g` stable maps modeled on a prestable map `F`
over a field `K` to an `r`-dimensional projective target with polarization `a`, pairing
`c₁(β) = (r + 1) deg_a(F)`. -/
noncomputable def projectiveVirtualDim (a : LineBundleClass V) (r : ℕ) (g : ℤ) : ℤ :=
  _root_.AlgebraicGeometry.stableMapVirtualDim (r : ℤ) g (((r : ℤ) + 1) * F.degree K a) n

/-- Unfolding equation for `PrestableMap.projectiveVirtualDim`. -/
theorem projectiveVirtualDim_def (a : LineBundleClass V) (r : ℕ) (g : ℤ) :
    F.projectiveVirtualDim K a r g =
      _root_.AlgebraicGeometry.stableMapVirtualDim (r : ℤ) g (((r : ℤ) + 1) * F.degree K a) n :=
  rfl

/-- Genus-zero projective virtual dimension `(r + 1) deg_a(F) + r - 3 + n`. -/
@[simp, grind =]
theorem projectiveVirtualDim_genus_zero (a : LineBundleClass V) (r : ℕ) :
    F.projectiveVirtualDim K a r 0 =
      ((r : ℤ) + 1) * F.degree K a + (r : ℤ) - 3 + (n : ℤ) := by
  rw [projectiveVirtualDim_def, _root_.AlgebraicGeometry.stableMapVirtualDim_def]
  ring

/-- For unpointed genus-zero maps to a projective plane (`r = 2`, `n = 0`), the expected virtual
dimension equals `3 deg_a(F) - 1`. -/
@[grind =]
theorem projectiveVirtualDim_plane_genus_zero_unpointed
    {F₀ : PrestableMap q 0} (a : LineBundleClass V) :
    F₀.projectiveVirtualDim K a 2 0 = 3 * F₀.degree K a - 1 := by
  rw [projectiveVirtualDim_genus_zero]
  ring

/-- For the trivial polarization `1`, `projectiveVirtualDim` simplifies to `(r - 3)(1 - g) + n`. -/
@[simp]
theorem projectiveVirtualDim_one (r : ℕ) (g : ℤ) :
    F.projectiveVirtualDim K 1 r g = ((r : ℤ) - 3) * (1 - g) + (n : ℤ) := by
  rw [projectiveVirtualDim_def, degree_one, mul_zero,
    _root_.AlgebraicGeometry.stableMapVirtualDim_def]
  ring

/-- Constant prestable maps have degree `0` and virtual dimension `(r - 3)(1 - g) + n`. -/
@[simp]
theorem projectiveVirtualDim_const
    (P : PointedPrestableFamily (_root_.AlgebraicGeometry.Spec (.of K)) n)
    (σ : _root_.AlgebraicGeometry.Spec (.of K) ⟶ V) (hσ : σ ≫ q = 𝟙 _)
    (a : LineBundleClass V) (r : ℕ) (g : ℤ) :
    (const P σ hσ).projectiveVirtualDim K a r g = ((r : ℤ) - 3) * (1 - g) + (n : ℤ) := by
  rw [projectiveVirtualDim_def, degree_const, mul_zero,
    _root_.AlgebraicGeometry.stableMapVirtualDim_def]
  ring

/-- Compatibility of `projectiveVirtualDim` with postcomposition along a target morphism. -/
@[simp]
theorem projectiveVirtualDim_postcomp {rW : W ⟶ _root_.AlgebraicGeometry.Spec (.of K)}
    (h : V ⟶ W) (hh : h ≫ rW = q) (a : LineBundleClass W) (r : ℕ) (g : ℤ) :
    (F.postcomp h hh).projectiveVirtualDim K a r g =
      F.projectiveVirtualDim K (LineBundleClass.pullback h a) r g := by
  rw [projectiveVirtualDim_def, projectiveVirtualDim_def, degree_postcomp]

/-- Isomorphic prestable maps have the same projective virtual dimension. -/
theorem projectiveVirtualDim_eq_of_iso {G : PrestableMap q n} (e : F ≅ G)
    (a : LineBundleClass V) (r : ℕ) (g : ℤ) :
    F.projectiveVirtualDim K a r g = G.projectiveVirtualDim K a r g := by
  rw [projectiveVirtualDim_def, projectiveVirtualDim_def, F.degree_eq_of_iso K e a]

/-- The projective virtual dimension is invariant under extension of the base field `L / K`. -/
theorem projectiveVirtualDim_pullback {L : Type u} [Field L] [Algebra K L]
    (a : LineBundleClass V) (r : ℕ) (g : ℤ) :
    (F.pullback (_root_.AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))).projectiveVirtualDim
        L (LineBundleClass.pullback (Limits.pullback.fst q _) a) r g =
      F.projectiveVirtualDim K a r g := by
  rw [projectiveVirtualDim_def, projectiveVirtualDim_def, F.degree_pullback K a]

end ProjectiveVirtualDim

end TauCeti.AlgebraicGeometry.PrestableMap

namespace AlgebraicGeometry

/-! ### Genus-zero `ψ`-class intersection numbers, string/dilaton equations, and uniqueness -/

/-- Witten's genus-zero `ψ`-class intersection number `⟨τ_{a₀} ⋯ τ_{a_{n - 1}}⟩₀` on
`M̄_{0, n}`, equal to the multinomial coefficient `(n - 3)! / ∏ᵢ (aᵢ)!` when `3 ≤ n` and
`∑ᵢ aᵢ = n - 3`, and `0` otherwise. -/
def genusZeroPsiIntegral (n : ℕ) (a : Fin n → ℕ) : ℕ :=
  if 3 ≤ n ∧ ∑ i, a i = n - 3 then Nat.multinomial Finset.univ a else 0

/-- Unfolding equation for `genusZeroPsiIntegral`. -/
theorem genusZeroPsiIntegral_def (n : ℕ) (a : Fin n → ℕ) :
    genusZeroPsiIntegral n a =
      if 3 ≤ n ∧ ∑ i, a i = n - 3 then Nat.multinomial Finset.univ a else 0 :=
  rfl

private lemma genusZeroPsiIntegral_eq_zero_of_lt {n : ℕ} (hn : n < 3) (a : Fin n → ℕ) :
    genusZeroPsiIntegral n a = 0 := by
  rw [genusZeroPsiIntegral_def, ite_eq_right (by omega)]

private lemma genusZeroPsiIntegral_eq_zero_of_sum_ne {n : ℕ} {a : Fin n → ℕ}
    (ha : ∑ i, a i ≠ n - 3) :
    genusZeroPsiIntegral n a = 0 := by
  rw [genusZeroPsiIntegral_def, ite_eq_right (fun h ↦ ha h.2)]

/-- Clearing-denominators factorial identity `(∏ᵢ (aᵢ)!) * ⟨τ_{a₀} ⋯ τ_{a_{n - 1}}⟩₀ = (n - 3)!`
when `3 ≤ n` and `∑ᵢ aᵢ = n - 3`. -/
theorem prod_factorial_mul_genusZeroPsiIntegral {n : ℕ} (hn : 3 ≤ n)
    {a : Fin n → ℕ} (ha : ∑ i, a i = n - 3) :
    (∏ i, (a i).factorial) * genusZeroPsiIntegral n a = (n - 3).factorial := by
  rw [genusZeroPsiIntegral_def, ite_eq_left ⟨hn, ha⟩, Nat.multinomial_spec, ha]

/-- Three-point genus-zero normalization `⟨τ₀ τ₀ τ₀⟩₀ = 1`. -/
@[simp, grind =]
theorem genusZeroPsiIntegral_three_zero : genusZeroPsiIntegral 3 0 = 1 := by
  decide

/-- Permutation invariance of Witten's genus-zero `ψ`-class intersection numbers under `S_n`. -/
theorem genusZeroPsiIntegral_comp_perm {n : ℕ} (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    genusZeroPsiIntegral n (a ∘ σ) = genusZeroPsiIntegral n a := by
  have hsum : ∑ i, a (σ i) = ∑ i, a i := Equiv.sum_comp σ a
  have hprod : ∏ i, (a (σ i)).factorial = ∏ i, (a i).factorial :=
    Equiv.prod_comp σ (fun k ↦ (a k).factorial)
  by_cases h : 3 ≤ n ∧ ∑ i, a i = n - 3
  · have h' : 3 ≤ n ∧ ∑ i, (a ∘ σ) i = n - 3 := ⟨h.1, by simpa using hsum.trans h.2⟩
    have hpos : 0 < ∏ i, (a i).factorial :=
      Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      (∏ i, (a i).factorial) * genusZeroPsiIntegral n (a ∘ σ)
          = (∏ i, ((a ∘ σ) i).factorial) * genusZeroPsiIntegral n (a ∘ σ) := by
              rw [← hprod]; rfl
      _ = (n - 3).factorial := prod_factorial_mul_genusZeroPsiIntegral h'.1 h'.2
      _ = (∏ i, (a i).factorial) * genusZeroPsiIntegral n a :=
            (prod_factorial_mul_genusZeroPsiIntegral h.1 h.2).symm
  · have h' : ¬(3 ≤ n ∧ ∑ i, (a ∘ σ) i = n - 3) := by
      rintro ⟨h1, h2⟩
      exact h ⟨h1, hsum.symm.trans h2⟩
    rw [genusZeroPsiIntegral_def, ite_eq_right h', genusZeroPsiIntegral_def, ite_eq_right h]

private lemma sum_update_pred {n : ℕ} (a : Fin n → ℕ) {j : Fin n} (hj : 1 ≤ a j) :
    (∑ i : Fin n, Function.update a j (a j - 1) i) + 1 = ∑ i : Fin n, a i := by
  have hsplit := Finset.add_sum_erase Finset.univ (Function.update a j (a j - 1))
    (Finset.mem_univ j)
  rw [Function.update_self] at hsplit
  have hsplit_a := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
  have herase :
      ∑ i ∈ Finset.univ.erase j, Function.update a j (a j - 1) i =
        ∑ i ∈ Finset.univ.erase j, a i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ a
  omega

/-- Genus-zero string equation: for `3 ≤ n`, inserting a marking of weight `0` satisfies
`⟨τ₀ τ_{a₀} ⋯ τ_{a_{n - 1}}⟩₀ = ∑_{j : a_j ≥ 1} ⟨τ_{a₀} ⋯ τ_{a_j - 1} ⋯ τ_{a_{n - 1}}⟩₀`. -/
theorem genusZeroPsiIntegral_cons_zero {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℕ) :
    genusZeroPsiIntegral (n + 1) (Fin.cons 0 a) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ a j),
        genusZeroPsiIntegral n (Function.update a j (a j - 1)) := by
  let c0 : Fin (n + 1) → ℕ := Fin.cons 0 a
  have hsum_cons : ∑ i : Fin (n + 1), c0 i = ∑ i : Fin n, a i := by
    rw [Fin.sum_univ_succ]; simp [c0]
  by_cases ha : ∑ i : Fin n, a i = n - 2
  · have hcond_lhs : 3 ≤ n + 1 ∧ ∑ i : Fin (n + 1), c0 i = (n + 1) - 3 := ⟨by omega, by omega⟩
    have hpos : 0 < ∏ i : Fin n, (a i).factorial :=
      Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hlhs :
        (∏ i : Fin n, (a i).factorial) * genusZeroPsiIntegral (n + 1) c0 = (n - 2).factorial := by
      have hprod_cons : (∏ i : Fin (n + 1), (c0 i).factorial) = ∏ i : Fin n, (a i).factorial := by
        rw [Fin.prod_univ_succ]; simp [c0]
      rw [← hprod_cons, prod_factorial_mul_genusZeroPsiIntegral hcond_lhs.1 hcond_lhs.2]
      exact congrArg Nat.factorial (by omega)
    change (∏ i : Fin n, (a i).factorial) * genusZeroPsiIntegral (n + 1) c0 = _
    rw [hlhs, Finset.mul_sum]
    have hterm :
        ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ a j),
          (∏ i : Fin n, (a i).factorial) *
              genusZeroPsiIntegral n (Function.update a j (a j - 1)) =
            a j * (n - 3).factorial := by
      intro j hj
      have hj1 : 1 ≤ a j := (Finset.mem_filter.mp hj).2
      have hsum_upd : ∑ i : Fin n, Function.update a j (a j - 1) i = n - 3 := by
        have hup := sum_update_pred a hj1; omega
      have hprod_upd :
          ∏ i : Fin n, (a i).factorial =
            a j * ∏ i : Fin n, (Function.update a j (a j - 1) i).factorial := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (a i).factorial) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ
            (fun i ↦ (Function.update a j (a j - 1) i).factorial) (Finset.mem_univ j)]
        have hfac : (a j).factorial = a j * (a j - 1).factorial := by
          cases h_aj : a j with
          | zero => omega
          | succ m => simp [Nat.factorial_succ]
        have herase_prod :
            ∏ i ∈ Finset.univ.erase j, (Function.update a j (a j - 1) i).factorial =
              ∏ i ∈ Finset.univ.erase j, (a i).factorial := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [Function.update_self, herase_prod, hfac, mul_assoc]
      rw [hprod_upd, mul_assoc, prod_factorial_mul_genusZeroPsiIntegral hn hsum_upd]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_filter :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ a j), a j) = ∑ j : Fin n, a j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    rw [hsum_filter, ha]
    cases h_n2 : n - 2 with
    | zero => omega
    | succ m =>
      have hm : n - 3 = m := by omega
      rw [hm, ← Nat.factorial_succ]
  · have hcond_lhs : ¬(3 ≤ n + 1 ∧ ∑ i : Fin (n + 1), c0 i = (n + 1) - 3) := by
      rintro ⟨_, h2⟩; apply ha; omega
    change genusZeroPsiIntegral (n + 1) c0 = _
    rw [genusZeroPsiIntegral_def, ite_eq_right hcond_lhs]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ a j := (Finset.mem_filter.mp hj).2
    have hsum_upd : ∑ i : Fin n, Function.update a j (a j - 1) i ≠ n - 3 := by
      have hup := sum_update_pred a hj1; omega
    exact genusZeroPsiIntegral_eq_zero_of_sum_ne hsum_upd

/-- Genus-zero dilaton equation: for `3 ≤ n`, inserting a marking of weight `1` satisfies
`⟨τ₁ τ_{a₀} ⋯ τ_{a_{n - 1}}⟩₀ = (n - 2) ⟨τ_{a₀} ⋯ τ_{a_{n - 1}}⟩₀`. -/
theorem genusZeroPsiIntegral_cons_one {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℕ) :
    genusZeroPsiIntegral (n + 1) (Fin.cons 1 a) =
      (n - 2) * genusZeroPsiIntegral n a := by
  let c1 : Fin (n + 1) → ℕ := Fin.cons 1 a
  have hsum_cons : ∑ i : Fin (n + 1), c1 i = 1 + ∑ i : Fin n, a i := by
    rw [Fin.sum_univ_succ]; simp [c1]
  by_cases ha : ∑ i : Fin n, a i = n - 3
  · have hcond_lhs : 3 ≤ n + 1 ∧ ∑ i : Fin (n + 1), c1 i = (n + 1) - 3 := ⟨by omega, by omega⟩
    have hpos : 0 < ∏ i : Fin n, (a i).factorial :=
      Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hprod_cons : (∏ i : Fin (n + 1), (c1 i).factorial) = ∏ i : Fin n, (a i).factorial := by
      rw [Fin.prod_univ_succ]; simp [c1]
    calc
      (∏ i : Fin n, (a i).factorial) * genusZeroPsiIntegral (n + 1) c1
          = (∏ i : Fin (n + 1), (c1 i).factorial) *
              genusZeroPsiIntegral (n + 1) c1 := by rw [hprod_cons]
      _ = ((n + 1) - 3).factorial :=
            prod_factorial_mul_genusZeroPsiIntegral hcond_lhs.1 hcond_lhs.2
      _ = (n - 2) * (n - 3).factorial := by
            have h1 : (n + 1) - 3 = (n - 3) + 1 := by omega
            have h2 : n - 2 = (n - 3) + 1 := by omega
            rw [h1, h2, Nat.factorial_succ]
      _ = (n - 2) * ((∏ i : Fin n, (a i).factorial) * genusZeroPsiIntegral n a) := by
            rw [prod_factorial_mul_genusZeroPsiIntegral hn ha]
      _ = (∏ i : Fin n, (a i).factorial) * ((n - 2) * genusZeroPsiIntegral n a) := by ring
  · have hcond_lhs : ¬(3 ≤ n + 1 ∧ ∑ i : Fin (n + 1), c1 i = (n + 1) - 3) := by
      rintro ⟨_, h2⟩; apply ha; omega
    change genusZeroPsiIntegral (n + 1) c1 = _
    rw [genusZeroPsiIntegral_def, ite_eq_right hcond_lhs,
      genusZeroPsiIntegral_eq_zero_of_sum_ne ha, mul_zero]

/-- Recursive uniqueness of Witten's genus-zero `ψ`-class intersection numbers: any `S_n`-symmetric
family `I` into a commutative semiring `R` that vanishes outside `3 ≤ n ∧ ∑ᵢ aᵢ = n - 3`, satisfies
`I 3 0 = 1`, and obeys the genus-zero string equation coincides identically with
`(genusZeroPsiIntegral n a : R)`. -/
theorem eq_cast_genusZeroPsiIntegral_of_string {R : Type*} [CommSemiring R]
    (I : ∀ n : ℕ, (Fin n → ℕ) → R)
    (hperm : ∀ (n : ℕ) (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)), I n (a ∘ σ) = I n a)
    (hvanish : ∀ (n : ℕ) (a : Fin n → ℕ), n < 3 ∨ ∑ i, a i ≠ n - 3 → I n a = 0)
    (hnorm : I 3 0 = 1)
    (hstring : ∀ {n : ℕ}, 3 ≤ n → ∀ a : Fin n → ℕ,
      I (n + 1) (Fin.cons 0 a) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ a j),
          I n (Function.update a j (a j - 1)))
    (n : ℕ) (a : Fin n → ℕ) :
    I n a = (genusZeroPsiIntegral n a : R) := by
  induction n with
  | zero =>
    rw [hvanish 0 a (Or.inl (by omega)), genusZeroPsiIntegral_eq_zero_of_lt (by omega),
      Nat.cast_zero]
  | succ n ih =>
    by_cases hn3 : n + 1 < 3
    · rw [hvanish (n + 1) a (Or.inl hn3), genusZeroPsiIntegral_eq_zero_of_lt hn3, Nat.cast_zero]
    · by_cases hsum : ∑ i : Fin (n + 1), a i = (n + 1) - 3
      · by_cases hn_eq : n + 1 = 3
        · obtain rfl : n = 2 := by omega
          have hsum0 : ∑ j : Fin 3, a j = 0 := hsum
          have ha0 : a = 0 := by
            ext i
            have hi : a i ≤ ∑ j : Fin 3, a j :=
              Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)
            exact Nat.eq_zero_of_le_zero (hi.trans hsum0.le)
          subst ha0
          rw [hnorm, genusZeroPsiIntegral_three_zero, Nat.cast_one]
        · have hn_ge : 3 ≤ n := by omega
          have hex0 : ∃ i₀ : Fin (n + 1), a i₀ = 0 := by
            by_contra hall
            push Not at hall
            have hle : ∑ _i : Fin (n + 1), 1 ≤ ∑ i : Fin (n + 1), a i :=
              Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hall i)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_one] at hle
            omega
          obtain ⟨i₀, hi₀⟩ := hex0
          let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
          let b : Fin n → ℕ := fun j ↦ (a ∘ σ) j.succ
          have hcons : a ∘ σ = Fin.cons 0 b := by
            ext k
            refine Fin.cases ?_ (fun j ↦ rfl) k
            simp [σ, Equiv.swap_apply_left, hi₀]
          have hI : I (n + 1) a = I (n + 1) (Fin.cons 0 b) := by
            rw [← hcons, hperm (n + 1) a σ]
          have hP : genusZeroPsiIntegral (n + 1) a =
              genusZeroPsiIntegral (n + 1) (Fin.cons 0 b) := by
            rw [← hcons, genusZeroPsiIntegral_comp_perm a σ]
          rw [hI, hP, hstring hn_ge b, genusZeroPsiIntegral_cons_zero hn_ge b, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact ih (Function.update b j (b j - 1))
      · rw [hvanish (n + 1) a (Or.inr hsum), genusZeroPsiIntegral_eq_zero_of_sum_ne hsum,
          Nat.cast_zero]

/-! ### Quantum multiplication and algebraic WDVV associativity -/

section QuantumMul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Quantum multiplication `(u, v) ↦ u ⋆ v` on the free module `Fin m → R` attached to an inverse
metric matrix `η` and third-derivative tensor `Φ₃`, defined as an `R`-bilinear map satisfying
`(eᵢ ⋆ eⱼ)_l = ∑ k, Φ₃ i j k * η k l`. -/
def tensorQuantumMul (η : Matrix (Fin m) (Fin m) R) (Φ₃ : Fin m → Fin m → Fin m → R) :
    (Fin m → R) →ₗ[R] (Fin m → R) →ₗ[R] (Fin m → R) :=
  LinearMap.mk₂ R
    (fun u v l ↦ ∑ i, ∑ j, ∑ k, u i * v j * Φ₃ i j k * η k l)
    (fun u₁ u₂ v ↦ by
      ext l
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      ext l
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      ring)
    (fun u v₁ v₂ ↦ by
      ext l
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      ext l
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      ring)

/-- Unfolding equation for `tensorQuantumMul`. -/
theorem tensorQuantumMul_def (η : Matrix (Fin m) (Fin m) R) (Φ₃ : Fin m → Fin m → Fin m → R)
    (u v : Fin m → R) :
    tensorQuantumMul η Φ₃ u v = fun l ↦ ∑ i, ∑ j, ∑ k, u i * v j * Φ₃ i j k * η k l :=
  rfl

/-- Coordinate formula for the quantum product `tensorQuantumMul η Φ₃ u v`. -/
@[simp, grind =]
theorem tensorQuantumMul_apply (η : Matrix (Fin m) (Fin m) R) (Φ₃ : Fin m → Fin m → Fin m → R)
    (u v : Fin m → R) (l : Fin m) :
    tensorQuantumMul η Φ₃ u v l = ∑ i, ∑ j, ∑ k, u i * v j * Φ₃ i j k * η k l :=
  rfl

/-- Evaluation of `tensorQuantumMul` on standard basis vectors
`(eᵢ ⋆ eⱼ)_l = ∑ k, Φ₃ i j k * η k l`. -/
@[grind =]
theorem tensorQuantumMul_single (η : Matrix (Fin m) (Fin m) R) (Φ₃ : Fin m → Fin m → Fin m → R)
    (i j l : Fin m) :
    tensorQuantumMul η Φ₃ (Pi.single i (1 : R)) (Pi.single j (1 : R)) l =
      ∑ k, Φ₃ i j k * η k l := by
  rw [tensorQuantumMul_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, one_mul]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Predicate asserting that an inverse metric matrix `η` and third-derivative tensor `Φ₃` on
`Fin m → R` satisfy the Witten–Dijkgraaf–Verlinde–Verlinde (WDVV) associativity equations
`∑ k, ∑ l, Φ₃ i j k * η k l * Φ₃ l a b = ∑ k, ∑ l, Φ₃ j a k * η k l * Φ₃ l i b`. -/
class SatisfiesTensorWDVV (η : Matrix (Fin m) (Fin m) R)
    (Φ₃ : Fin m → Fin m → Fin m → R) : Prop where
  /-- Quadratic WDVV relation on the third-derivative tensor `Φ₃` contracted with `η`. -/
  wdvv : ∀ i j a b : Fin m,
    ∑ k, ∑ l, Φ₃ i j k * η k l * Φ₃ l a b = ∑ k, ∑ l, Φ₃ j a k * η k l * Φ₃ l i b

/-- Unfolding characterization for `SatisfiesTensorWDVV`. -/
@[grind =]
theorem satisfiesTensorWDVV_iff (η : Matrix (Fin m) (Fin m) R) (Φ₃ : Fin m → Fin m → Fin m → R) :
    SatisfiesTensorWDVV η Φ₃ ↔
      ∀ i j a b : Fin m,
        ∑ k, ∑ l, Φ₃ i j k * η k l * Φ₃ l a b = ∑ k, ∑ l, Φ₃ j a k * η k l * Φ₃ l i b :=
  ⟨fun h ↦ h.wdvv, fun h ↦ ⟨h⟩⟩

/-- Commutativity of `tensorQuantumMul` when `Φ₃` is symmetric in its first two indices. -/
theorem tensorQuantumMul_comm {η : Matrix (Fin m) (Fin m) R} {Φ₃ : Fin m → Fin m → Fin m → R}
    (h12 : ∀ i j k, Φ₃ i j k = Φ₃ j i k) (u v : Fin m → R) :
    tensorQuantumMul η Φ₃ u v = tensorQuantumMul η Φ₃ v u := by
  ext l
  rw [tensorQuantumMul_apply, tensorQuantumMul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h12 i j k]
  ring

/-- Left multiplicative identity of the basis vector `e₀ = Pi.single ⟨0, hm⟩ 1` under the string
unit condition `∑ k, Φ₃ 0 j k * η k l = δ_{j, l}`. -/
theorem tensorQuantumMul_single_zero_left {η : Matrix (Fin m) (Fin m) R}
    {Φ₃ : Fin m → Fin m → Fin m → R} (hm : 0 < m)
    (hunit : ∀ j l : Fin m, ∑ k, Φ₃ ⟨0, hm⟩ j k * η k l = if j = l then 1 else 0)
    (v : Fin m → R) :
    tensorQuantumMul η Φ₃ (Pi.single (⟨0, hm⟩ : Fin m) (1 : R)) v = v := by
  let idx0 : Fin m := ⟨0, hm⟩
  let e0 : Fin m → R := Pi.single idx0 (1 : R)
  have he0 : e0 idx0 = 1 := Pi.single_eq_same (M := fun _ : Fin m ↦ R) idx0 1
  ext l
  change tensorQuantumMul η Φ₃ e0 v l = v l
  rw [tensorQuantumMul_apply, Finset.sum_eq_single idx0]
  · have hswap :
        (∑ j, ∑ k, e0 idx0 * v j * Φ₃ idx0 j k * η k l) =
          ∑ j, v j * if j = l then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hunit j l, he0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hswap]
    simp
  · intro i _ hi
    have hi0 : e0 i = 0 := Pi.single_eq_of_ne (M := fun _ : Fin m ↦ R) hi 1
    simp [hi0]
  · intro h0
    exact absurd (Finset.mem_univ idx0) h0

private lemma tensorQuantumMul_assoc_basis_lhs {η : Matrix (Fin m) (Fin m) R}
    (Φ₃ : Fin m → Fin m → Fin m → R) (hη_symm : η.IsSymm) (i j a : Fin m) :
    tensorQuantumMul η Φ₃ (tensorQuantumMul η Φ₃ (Pi.single i (1 : R)) (Pi.single j (1 : R)))
        (Pi.single a (1 : R)) =
      η.mulVecLin (fun b ↦ ∑ k, ∑ l, Φ₃ i j k * η k l * Φ₃ l a b) := by
  ext r
  rw [tensorQuantumMul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  have h1 :
      (∑ l, ∑ a', ∑ b, tensorQuantumMul η Φ₃ (Pi.single i (1 : R)) (Pi.single j (1 : R)) l *
          Pi.single (M := fun _ : Fin m ↦ R) a 1 a' * Φ₃ l a' b * η b r) =
        ∑ l, ∑ b, (∑ k, Φ₃ i j k * η k l) * Φ₃ l a b * η b r := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tensorQuantumMul_single, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same (M := fun _ : Fin m ↦ R) a 1, mul_one]
    · intro a' _ ha'
      rw [Pi.single_eq_of_ne (M := fun _ : Fin m ↦ R) ha' 1]
      simp
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  change (∑ l, ∑ a', ∑ b, tensorQuantumMul η Φ₃ (Pi.single i (1 : R)) (Pi.single j (1 : R)) l *
      Pi.single (M := fun _ : Fin m ↦ R) a 1 a' * Φ₃ l a' b * η b r) = _
  rw [h1]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hη_br : η b r = η r b := by
    have htr := congr_fun (congr_fun hη_symm r) b
    rw [Matrix.transpose_apply] at htr
    exact htr
  rw [hη_br, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Algebraic WDVV equivalence: for a `3`-tensor `Φ₃` symmetric in its first two arguments and a
symmetric matrix `η` whose associated linear map `η.mulVecLin` is injective, associativity of
`tensorQuantumMul η Φ₃` on `Fin m → R` is equivalent to `SatisfiesTensorWDVV η Φ₃`. -/
theorem tensorQuantumMul_assoc_iff_satisfiesTensorWDVV {η : Matrix (Fin m) (Fin m) R}
    {Φ₃ : Fin m → Fin m → Fin m → R}
    (h12 : ∀ i j k, Φ₃ i j k = Φ₃ j i k)
    (hη_symm : η.IsSymm)
    (hη_inj : Function.Injective η.mulVecLin) :
    (∀ u v w : Fin m → R,
      tensorQuantumMul η Φ₃ (tensorQuantumMul η Φ₃ u v) w =
        tensorQuantumMul η Φ₃ u (tensorQuantumMul η Φ₃ v w)) ↔
      SatisfiesTensorWDVV η Φ₃ := by
  let e : Fin m → Fin m → R := fun idx ↦ Pi.single idx (1 : R)
  have hbasis_rhs (i j a : Fin m) :
      tensorQuantumMul η Φ₃ (e i) (tensorQuantumMul η Φ₃ (e j) (e a)) =
        η.mulVecLin (fun b ↦ ∑ k, ∑ l, Φ₃ j a k * η k l * Φ₃ l i b) := by
    rw [tensorQuantumMul_comm h12 (e i), tensorQuantumMul_assoc_basis_lhs Φ₃ hη_symm j a i]
  constructor
  · intro hassoc
    rw [satisfiesTensorWDVV_iff]
    intro i j a b
    have heq := hassoc (e i) (e j) (e a)
    rw [tensorQuantumMul_assoc_basis_lhs Φ₃ hη_symm i j a, hbasis_rhs i j a] at heq
    exact congr_fun (hη_inj heq) b
  · intro hwdvv u v w
    have hbasis_eq (i j a : Fin m) :
        tensorQuantumMul η Φ₃ (tensorQuantumMul η Φ₃ (e i) (e j)) (e a) =
          tensorQuantumMul η Φ₃ (e i) (tensorQuantumMul η Φ₃ (e j) (e a)) := by
      rw [tensorQuantumMul_assoc_basis_lhs Φ₃ hη_symm i j a, hbasis_rhs i j a]
      congr 1
      ext b
      exact hwdvv.wdvv i j a b
    have hexpand (x : Fin m → R) : x = ∑ i, x i • e i := by
      ext r
      rw [Finset.sum_apply]
      have hterm : ∀ i : Fin m, (x i • e i) r = if i = r then x i else 0 := by
        intro i
        by_cases hir : i = r
        · subst hir
          have hsame : e i i = 1 := Pi.single_eq_same (M := fun _ : Fin m ↦ R) i 1
          simp [hsame]
        · have hne : e i r = 0 := Pi.single_eq_of_ne (M := fun _ : Fin m ↦ R) (Ne.symm hir) 1
          simp [hir, hne]
      simp_rw [hterm]
      simp
    let Q := tensorQuantumMul η Φ₃
    change Q (Q u v) w = Q u (Q v w)
    rw [hexpand u, hexpand v, hexpand w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbasis_eq i j a]

/-- Specialization of `tensorQuantumMul_assoc_iff_satisfiesTensorWDVV` to invertible symmetric
matrices `η` (`IsUnit η.det`). -/
theorem tensorQuantumMul_assoc_iff_satisfiesTensorWDVV_of_isUnit_det {η : Matrix (Fin m) (Fin m) R}
    {Φ₃ : Fin m → Fin m → Fin m → R}
    (h12 : ∀ i j k, Φ₃ i j k = Φ₃ j i k)
    (hη_symm : η.IsSymm)
    (hη_det : IsUnit η.det) :
    (∀ u v w : Fin m → R,
      tensorQuantumMul η Φ₃ (tensorQuantumMul η Φ₃ u v) w =
        tensorQuantumMul η Φ₃ u (tensorQuantumMul η Φ₃ v w)) ↔
      SatisfiesTensorWDVV η Φ₃ :=
  tensorQuantumMul_assoc_iff_satisfiesTensorWDVV h12 hη_symm
    (Matrix.mulVec_injective_of_isUnit (η.isUnit_iff_isUnit_det.mpr hη_det))

end QuantumMul

section QuantumMulWitnesses

/-- Non-vacuity witness: over every nontrivial commutative ring `R`, there exist an invertible
symmetric matrix `η` and a nonzero symmetric `3`-tensor `Φ₃` on `Fin 3` satisfying WDVV. -/
theorem exists_satisfiesTensorWDVV_fin_three (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (η : Matrix (Fin 3) (Fin 3) R) (Φ₃ : Fin 3 → Fin 3 → Fin 3 → R),
      η.IsSymm ∧ IsUnit η.det ∧ Φ₃ ≠ 0 ∧ SatisfiesTensorWDVV η Φ₃ := by
  let Φ₃ : Fin 3 → Fin 3 → Fin 3 → R := fun i j k ↦ if i = j ∧ j = k then 1 else 0
  refine ⟨1, Φ₃, Matrix.isSymm_one, by simp, ?_, ?_⟩
  · intro h0
    have h1 := congr_fun (congr_fun (congr_fun h0 0) 0) 0
    simp [Φ₃] at h1
  · rw [satisfiesTensorWDVV_iff]
    intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [Φ₃, Matrix.one_apply]

/-- Non-tautology witness: over every nontrivial commutative ring `R`, there exist an invertible
symmetric matrix `η` and a completely symmetric `3`-tensor `Φ₃` on `Fin 3` violating WDVV. -/
theorem exists_not_satisfiesTensorWDVV_fin_three (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (η : Matrix (Fin 3) (Fin 3) R) (Φ₃ : Fin 3 → Fin 3 → Fin 3 → R),
      η.IsSymm ∧ IsUnit η.det ∧
        (∀ i j k, Φ₃ i j k = Φ₃ j i k) ∧
        (∀ i j k, Φ₃ i j k = Φ₃ i k j) ∧
        ¬ SatisfiesTensorWDVV η Φ₃ := by
  let Φ₃ : Fin 3 → Fin 3 → Fin 3 → R := fun i j k ↦
    if (i = 1 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 1) then 1 else 0
  refine ⟨1, Φ₃, Matrix.isSymm_one, by simp, ?_, ?_, ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Φ₃]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Φ₃]
  · intro h
    have h1 := h.wdvv 1 1 2 2
    let I₃ : Matrix (Fin 3) (Fin 3) R := 1
    have hlhs : ∑ k : Fin 3, ∑ l : Fin 3, Φ₃ 1 1 k * I₃ k l * Φ₃ l 2 2 = 0 := by
      simp [Φ₃, I₃, Matrix.one_apply]
    have hrhs : ∑ k : Fin 3, ∑ l : Fin 3, Φ₃ 1 2 k * I₃ k l * Φ₃ l 1 2 = 1 := by
      simp [Φ₃, I₃, Matrix.one_apply]
    change ∑ k : Fin 3, ∑ l : Fin 3, Φ₃ 1 1 k * I₃ k l * Φ₃ l 2 2 =
      ∑ k : Fin 3, ∑ l : Fin 3, Φ₃ 1 2 k * I₃ k l * Φ₃ l 1 2 at h1
    rw [hlhs, hrhs] at h1
    exact zero_ne_one h1

end QuantumMulWitnesses

end AlgebraicGeometry
