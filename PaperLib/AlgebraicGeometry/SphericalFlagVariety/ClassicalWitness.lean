module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicLie
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.SignedPerm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalPoints
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.TypeAModel

/-!
# Type `A_l` and `C_l` Lie-Spherical Double Flag Witnesses

This module proves Lie-level symmetric double-flag sphericity
`t.IsLieSphericalDoubleFlag ht K ({i}ᶜ)` for types `A_l` (all maximal parabolics) and `C_l`
(nodes `1` and `l`), and provides the shared matrix-conjugation and skew-symmetric peeling
helpers reused by `OrthogonalWitness` for types `B_l` and `D_l`.

## Main declarations

- Matrix-unit multiplication and conjugation helpers: `single_mul_apply`, `mul_single_apply`,
  `map_inv_eq_of_mul_eq_one`, `signedPerm_conj_apply`,
  `entry_eq_zero_of_signedPerm_conj_strictUpper`, `exists_prod_unip_block`.
- Vanishing and peeling helpers: `skew_zero_of_step2`, `eq_zero_of_lower_and_deg`.
- Type `A_l` witnesses: `isLieSphericalDoubleFlag_A_compl_singleton` (all maximal parabolics
  `{k}ᶜ`), `isLieSphericalDoubleFlag_A1_compl_zero_algClosureRat` (concrete rank-`1` witness
  over `AlgebraicClosure ℚ`).
- Type `C_l` witnesses: `isLieSphericalDoubleFlag_C_compl_zero` (node `1`) and
  `isLieSphericalDoubleFlag_C_compl_last` (node `l`).
-/

public section

universe u

open scoped Matrix

namespace TauCeti.DynkinType

/-! ### Part 0: Shared Matrix and Peeling Helpers -/

section WitnessHelpers

/-- Entry `(a, b)` of the left product `Matrix.single p q c * Y` over a ring `K`. -/
theorem single_mul_apply {n : ℕ} {K : Type*} [Ring K]
    (p q : Fin n) (c : K) (Y : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (Matrix.single p q c * Y) a b = if a = p then c * Y q b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · rw [Matrix.single_apply]
    by_cases h : a = p
    · simp only [eq_true h, eq_true h.symm, and_self, ↓reduceIte]
    · simp only [eq_false h, eq_false (Ne.symm h), false_and, ↓reduceIte, zero_mul]
  · intro x _ hx
    have hne : ¬(p = a ∧ q = x) := fun h ↦ hx h.2.symm
    simp only [Matrix.single_apply, eq_false hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ q)).elim

/-- Entry `(a, b)` of the right product `Y * Matrix.single p q c` over a ring `K`. -/
theorem mul_single_apply {n : ℕ} {K : Type*} [Ring K]
    (Y : Matrix (Fin n) (Fin n) K) (p q : Fin n) (c : K) (a b : Fin n) :
    (Y * Matrix.single p q c) a b = if b = q then Y a p * c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · rw [Matrix.single_apply]
    by_cases h : b = q
    · simp only [eq_true h, eq_true h.symm, and_self, ↓reduceIte]
    · simp only [eq_false h, eq_false (Ne.symm h), and_false, ↓reduceIte, mul_zero]
  · intro x _ hx
    have hne : ¬(p = x ∧ q = b) := fun h ↦ hx h.1.symm
    simp only [Matrix.single_apply, eq_false hne, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ p)).elim

/-- If a matrix-valued monoid homomorphism satisfies `f g = U` and `U * V = 1`, then
`f g⁻¹ = V`. -/
theorem map_inv_eq_of_mul_eq_one {G : Type*} [Group G] {n : ℕ} {K : Type*} [Field K]
    (f : G →* Matrix (Fin n) (Fin n) K) {g : G} {U V : Matrix (Fin n) (Fin n) K}
    (hg : f g = U) (hUV : U * V = 1) : f g⁻¹ = V := by
  have h : f g⁻¹ * U = 1 := by rw [← hg, ← map_mul, inv_mul_cancel, map_one]
  calc f g⁻¹ = f g⁻¹ * (U * V) := by rw [hUV, Matrix.mul_one]
    _ = (f g⁻¹ * U) * V := by rw [Matrix.mul_assoc]
    _ = V := by rw [h, Matrix.one_mul]

/-- Entry `(r, s)` of `f g * M * f g⁻¹` when `f g` and `f g⁻¹` are opposite signed permutation
matrices for `σ` and sign map `ε`. -/
theorem signedPerm_conj_apply {G : Type*} [Group G] {n : ℕ} {K : Type*} [Field K]
    {f : G →* Matrix (Fin n) (Fin n) K} {σ : Equiv.Perm (Fin n)} {g : G} {ε : Fin n → K}
    (hg : ∀ r s, f g r s = if r = σ s then ε s else 0)
    (hgi : ∀ r s, f g⁻¹ r s = if s = σ r then ε r else 0)
    (M : Matrix (Fin n) (Fin n) K) (r s : Fin n) :
    (f g * M * f g⁻¹) r s = ε (σ.symm r) * ε (σ.symm s) * M (σ.symm r) (σ.symm s) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm s)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm r)]
    · rw [hg, hgi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [↓reduceIte]
      ring
    · intro c _ hc
      rw [hg]
      have hne : r ≠ σ c := fun h ↦ hc (by rw [h, Equiv.symm_apply_apply])
      simp only [eq_false hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro c _ hc
    rw [hgi]
    have hne : s ≠ σ c := fun h ↦ hc (by rw [h, Equiv.symm_apply_apply])
    simp only [eq_false hne, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- If conjugating `M` by a signed permutation matrix `f g` for `σ` yields a strictly
upper-triangular matrix, then `M a b = 0` whenever `σ b ≤ σ a`. -/
theorem entry_eq_zero_of_signedPerm_conj_strictUpper {G : Type*} [Group G] {n : ℕ}
    {K : Type*} [Field K] {f : G →* Matrix (Fin n) (Fin n) K} {σ : Equiv.Perm (Fin n)} {g : G}
    (hsp : IsSignedPerm f σ g) {M : Matrix (Fin n) (Fin n) K}
    (hU : ∀ r s : Fin n, s ≤ r → (f g * M * f g⁻¹) r s = 0)
    {a b : Fin n} (hab : σ b ≤ σ a) : M a b = 0 := by
  obtain ⟨ε, hε, hg, hgi⟩ := hsp
  have h0 := hU (σ a) (σ b) hab
  rw [signedPerm_conj_apply hg hgi, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0
  have hεa : ε a ≠ 0 := fun h ↦ by
    have := hε a; rw [h, zero_mul] at this; exact zero_ne_one this
  have hεb : ε b ≠ 0 := fun h ↦ by
    have := hε b; rw [h, zero_mul] at this; exact zero_ne_one this
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hεa hεb)

/-- Product of unipotent block matrices `1 + N i` supported on `p r ∧ ¬p s` yields an element
`g : G` with `f g = 1 + ∑ i, N i` and `f g⁻¹ = 1 - ∑ i, N i`. -/
theorem exists_prod_unip_block {G : Type*} [Group G] {n : ℕ} {K : Type*} [Field K]
    (f : G →* Matrix (Fin n) (Fin n) K) (p : Fin n → Prop)
    {m : ℕ} (N : Fin m → Matrix (Fin n) (Fin n) K)
    (hsupp : ∀ i r s, ¬(p r ∧ ¬p s) → N i r s = 0)
    (hex : ∀ i : Fin m, ∃ g : G, f g = 1 + N i) :
    ∃ g : G, f g = 1 + ∑ i : Fin m, N i ∧ f g⁻¹ = 1 - ∑ i : Fin m, N i := by
  have hmul0 : ∀ (A B : Matrix (Fin n) (Fin n) K),
      (∀ r s, ¬(p r ∧ ¬p s) → A r s = 0) →
      (∀ r s, ¬(p r ∧ ¬p s) → B r s = 0) → A * B = 0 := fun A B hA hB ↦ by
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : p c
    · rw [hA r c (fun h ↦ h.2 hc), zero_mul]
    · rw [hB c s (fun h ↦ hc h.1), mul_zero]
  have hbuild : ∀ T : Finset (Fin m),
      ∃ g : G, f g = 1 + ∑ i ∈ T, N i := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by rw [Finset.sum_empty, add_zero, map_one]⟩
    | @insert a T' ha ih =>
      obtain ⟨g1, hg1⟩ := hex a
      obtain ⟨g2, hg2⟩ := ih
      refine ⟨g1 * g2, ?_⟩
      rw [map_mul, hg1, hg2, Finset.sum_insert ha, add_mul, mul_add, mul_add,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      have hB : ∀ r s, ¬(p r ∧ ¬p s) → (∑ i ∈ T', N i) r s = 0 := fun r s hrs ↦ by
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ hsupp i r s hrs
      rw [hmul0 _ _ (hsupp a) hB]
      abel
  obtain ⟨g, hg⟩ := hbuild Finset.univ
  have hS : ∀ r s, ¬(p r ∧ ¬p s) → (∑ i : Fin m, N i) r s = 0 := fun r s hrs ↦ by
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hsupp i r s hrs
  have hinv : (1 + ∑ i : Fin m, N i) * (1 - ∑ i : Fin m, N i) = 1 := by
    rw [add_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      hmul0 _ _ hS hS]
    abel
  exact ⟨g, hg, map_inv_eq_of_mul_eq_one f hg hinv⟩

/-- Over a characteristic-zero field `K`, any skew-symmetric `l × l` matrix satisfying
`X 0 1 = 0` and the 2-step recurrence `X a (b + 1) = X a (b - 1)` for `a ≤ b`, `1 ≤ b`, `b + 1 < l`
is identically zero. -/
theorem skew_zero_of_step2 {K : Type*} [Field K] [CharZero K] {l : ℕ}
    (X : Fin l → Fin l → K)
    (hskew : ∀ a b, X a b = -X b a)
    (h01 : ∀ (h0 : 0 < l) (h1 : 1 < l), X ⟨0, h0⟩ ⟨1, h1⟩ = 0)
    (hstep : ∀ (a b : Fin l), a.1 ≤ b.1 → 1 ≤ b.1 → (hbl : b.1 + 1 < l) →
      X a ⟨b.1 + 1, hbl⟩ = X a ⟨b.1 - 1, by omega⟩) :
    ∀ a b : Fin l, X a b = 0 := by
  have hdiag : ∀ a : Fin l, X a a = 0 := fun a ↦ by
    have h := hskew a a
    have h2 : (2 : K) * X a a = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsub : ∀ n : ℕ, ∀ (hn : n + 1 < l), X ⟨n, by omega⟩ ⟨n + 1, hn⟩ = 0 := by
    intro n
    induction n with
    | zero => intro hn; exact h01 (by omega) hn
    | succ n ih =>
      intro hn
      have h1 := hstep ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ le_rfl (by dsimp; omega) hn
      rw [h1, hskew]
      have heq : (⟨n + 1 - 1, by omega⟩ : Fin l) = ⟨n, by omega⟩ := Fin.ext rfl
      rw [heq, ih (by omega), neg_zero]
  have hupper : ∀ d : ℕ, ∀ (a b : Fin l), a.1 ≤ b.1 → b.1 - a.1 = d → X a b = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab hd
      by_cases hd0 : d = 0
      · have : a = b := Fin.ext (by omega)
        subst this; exact hdiag a
      · by_cases hd1 : d = 1
        · have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hb]
          exact hsub a.1 (by omega)
        · let b' : Fin l := ⟨b.1 - 1, by omega⟩
          have h1 := hstep a b' (by dsimp [b']; omega) (by dsimp [b']; omega) (by dsimp [b']; omega)
          have hb_eq : (⟨b'.1 + 1, by dsimp [b']; omega⟩ : Fin l) = b :=
            Fin.ext (by dsimp [b']; omega)
          rw [hb_eq] at h1
          rw [h1]
          exact ih (d - 2) (by omega) a ⟨b'.1 - 1, by omega⟩
            (by dsimp [b']; omega) (by dsimp [b']; omega)
  intro a b
  by_cases hab : a.1 ≤ b.1
  · exact hupper (b.1 - a.1) a b hab rfl
  · rw [hskew, hupper (a.1 - b.1) b a (by omega) rfl, neg_zero]

/-- A matrix `Y` vanishing on `a ≤ b` and on `deg a ≤ deg b` for an antitone grading `deg` is
identically zero. -/
theorem eq_zero_of_lower_and_deg {n : ℕ} {K : Type*} [Zero K]
    {deg : Fin n → ℤ} (hdeg_anti : ∀ a b : Fin n, a ≤ b → deg b ≤ deg a)
    {Y : Matrix (Fin n) (Fin n) K}
    (hY_deg : ∀ a b : Fin n, deg a ≤ deg b → Y a b = 0)
    (hY_low : ∀ a b : Fin n, a ≤ b → Y a b = 0) : Y = 0 := by
  ext a b
  rw [Matrix.zero_apply]
  rcases le_total a b with hab | hba
  · exact hY_low a b hab
  · exact hY_deg a b (hdeg_anti b a hba)

end WitnessHelpers

/-! ### Part 1: Type `A_l` Classical Witnesses -/

section TypeAWitness

private def toMatAHom (l : ℕ) (hl : (DynkinType.A l).Valid) (K : Type u) [Field K] :
    (classicalDatumA l hl).points K →* Matrix (Fin (l + 1)) (Fin (l + 1)) K where
  toFun := toMatA
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem isLieSphericalDoubleFlag_A_compl_of_two_mul_le (l : ℕ)
    (hl : (DynkinType.A l).Valid) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (k : Fin (DynkinType.A l).rank) (h2m : 2 * (k.1 + 1) ≤ l + 1) :
    (DynkinType.A l).IsLieSphericalDoubleFlag hl K ({k}ᶜ) := by
  let m : ℕ := k.1 + 1
  let σ : Equiv.Perm (Fin (l + 1)) := Fin.revPerm
  obtain ⟨w0, ε, hε, hw0, hw0i⟩ := exists_signedPermA l hl K σ
  have hw0_sp : IsSignedPerm (toMatAHom l hl K) σ w0 := ⟨ε, hε, hw0, hw0i⟩
  let L : Matrix (Fin (l + 1)) (Fin (l + 1)) K := Matrix.of fun r s ↦
    if m ≤ r.1 ∧ s.1 < m ∧ r.1 + s.1 = 2 * m - 1 then 1 else 0
  have hL_supp : ∀ r s : Fin (l + 1), ¬(m ≤ r.1 ∧ s.1 < m) → L r s = 0 :=
    fun r s hrs ↦ by
    dsimp only [L, Matrix.of_apply]
    have hnot : ¬(m ≤ r.1 ∧ s.1 < m ∧ r.1 + s.1 = 2 * m - 1) :=
      fun h ↦ hrs ⟨h.1, h.2.1⟩
    simp only [eq_false hnot, ↓reduceIte]
  obtain ⟨u, hu, hui⟩ := exists_blockLowerExpA l hl K m L hL_supp
  refine (classicalDatumA l hl).isLieSphericalDoubleFlag_of_nilradical_disjoint K
    (traceBilin_nondegenerate_classicalDatumA l hl K) ({k}ᶜ) w0 (w0 * u) ?_
  intro (Y₁ : Matrix (Fin (l + 1)) (Fin (l + 1)) K) hY₁
    (Y₂ : Matrix (Fin (l + 1)) (Fin (l + 1)) K) hY₂ hsum
  have hY₁' := (mem_map_parabolicNilradical_A_compl_singleton_iff l hl K k Y₁).mp hY₁
  have hY₂' := (mem_map_parabolicNilradical_A_compl_singleton_iff l hl K k Y₂).mp hY₂
  have hsum' := (mem_map_borelNilradical_A_iff l hl K _).mp hsum
  let M : Matrix (Fin (l + 1)) (Fin (l + 1)) K := toMatA u * Y₂ * toMatA u⁻¹
  have hfact : ∀ r s,
      s ≤ r → (toMatAHom l hl K w0 * (Y₁ + M) * toMatAHom l hl K w0⁻¹) r s = 0 := by
    intro r s hrs
    have heq : toMatAHom l hl K w0 * (Y₁ + M) * toMatAHom l hl K w0⁻¹ =
        toMatA w0 * Y₁ * toMatA w0⁻¹ + toMatA (w0 * u) * Y₂ * toMatA (w0 * u)⁻¹ := by
      have hwu : toMatA (w0 * u) = toMatA w0 * toMatA u := rfl
      have hwui : toMatA (w0 * u)⁻¹ = toMatA u⁻¹ * toMatA w0⁻¹ := by
        rw [mul_inv_rev]; rfl
      rw [hwu, hwui]
      change toMatA w0 * (Y₁ + toMatA u * Y₂ * toMatA u⁻¹) * toMatA w0⁻¹ = _
      rw [mul_add, add_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact hsum' r s hrs
  have hlow : ∀ a b : Fin (l + 1), a ≤ b → (Y₁ + M) a b = 0 := fun a b hab ↦
    entry_eq_zero_of_signedPerm_conj_strictUpper hw0_sp hfact
      (Fin.le_def.mpr (by simp only [σ, Fin.revPerm_apply, Fin.val_rev]; omega))
  have hY₂_zero : Y₂ = 0 := by
    ext r s
    rw [Matrix.zero_apply]
    by_cases hrs : k.1 < r.1 ∨ s.1 ≤ k.1
    · exact hY₂' r s hrs
    · push Not at hrs
      have hr : r.1 < m := by dsimp [m]; omega
      have hs : m ≤ s.1 := by dsimp [m]; omega
      rcases le_total (r.1 + s.1) (2 * m - 1) with hle | hge
      · let b : Fin (l + 1) := ⟨2 * m - 1 - s.1, by omega⟩
        have hrb : r ≤ b := Fin.le_def.mpr (by dsimp [b]; omega)
        have h0 := hlow r b hrb
        rw [Matrix.add_apply, hY₁' r b (Or.inr (by dsimp [b, m]; omega)), zero_add] at h0
        have hMb : M r b = -Y₂ r s := by
          dsimp only [M]
          rw [hu, hui, mul_sub, Matrix.mul_one, add_mul, Matrix.one_mul, add_mul,
            Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
          have hLY : (L * Y₂) r b = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by
              rw [hL_supp r c (by omega), zero_mul]
          have hLYL : (L * Y₂ * L) r b = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by
              have hLYc : (L * Y₂) r c = 0 := by
                rw [Matrix.mul_apply]
                exact Finset.sum_eq_zero fun d _ ↦ by
                  rw [hL_supp r d (by omega), zero_mul]
              rw [hLYc, zero_mul]
          have hYL : (Y₂ * L) r b = Y₂ r s := by
            rw [Matrix.mul_apply, Finset.sum_eq_single s]
            · have hcond : m ≤ s.1 ∧ b.1 < m ∧ s.1 + b.1 = 2 * m - 1 := by dsimp [b]; omega
              dsimp only [L, Matrix.of_apply]
              simp only [eq_true hcond, ↓reduceIte, mul_one]
            · intro c _ hcs
              have hnot : ¬(m ≤ c.1 ∧ b.1 < m ∧ c.1 + b.1 = 2 * m - 1) := by
                intro ⟨_, _, heq⟩
                exact hcs (Fin.ext (by dsimp [b] at heq; omega))
              dsimp only [L, Matrix.of_apply]
              simp only [eq_false hnot, ↓reduceIte, mul_zero]
            · intro h; exact (h (Finset.mem_univ s)).elim
          rw [hY₂' r b (Or.inr (by dsimp [b, m]; omega)), hLY, hYL, hLYL]
          ring
        rw [hMb] at h0
        exact neg_eq_zero.mp h0
      · let a : Fin (l + 1) := ⟨2 * m - 1 - r.1, by omega⟩
        have has : a ≤ s := Fin.le_def.mpr (by dsimp [a]; omega)
        have h0 := hlow a s has
        rw [Matrix.add_apply, hY₁' a s (Or.inl (by dsimp [a, m]; omega)), zero_add] at h0
        have hMa : M a s = Y₂ r s := by
          dsimp only [M]
          rw [hu, hui, mul_sub, Matrix.mul_one, add_mul, Matrix.one_mul, add_mul,
            Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
          have hYL : (Y₂ * L) a s = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by
              rw [hL_supp c s (by omega), mul_zero]
          have hLYL : (L * Y₂ * L) a s = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by
              rw [hL_supp c s (by omega), mul_zero]
          have hLY : (L * Y₂) a s = Y₂ r s := by
            rw [Matrix.mul_apply, Finset.sum_eq_single r]
            · have hcond : m ≤ a.1 ∧ r.1 < m ∧ a.1 + r.1 = 2 * m - 1 := by dsimp [a]; omega
              dsimp only [L, Matrix.of_apply]
              simp only [eq_true hcond, ↓reduceIte, one_mul]
            · intro c _ hcr
              have hnot : ¬(m ≤ a.1 ∧ c.1 < m ∧ a.1 + c.1 = 2 * m - 1) := by
                intro ⟨_, _, heq⟩
                exact hcr (Fin.ext (by dsimp [a] at heq; omega))
              dsimp only [L, Matrix.of_apply]
              simp only [eq_false hnot, ↓reduceIte, zero_mul]
            · intro h; exact (h (Finset.mem_univ r)).elim
          rw [hY₂' a s (Or.inl (by dsimp [a, m]; omega)), hLY, hYL, hLYL]
          ring
        rw [hMa] at h0
        exact h0
  refine ⟨?_, hY₂_zero⟩
  have hM0 : M = 0 := by simp [M, hY₂_zero]
  change Y₁ = (0 : Matrix (Fin (l + 1)) (Fin (l + 1)) K)
  ext a b
  rw [Matrix.zero_apply]
  rcases le_total a b with hab | hba
  · have h0 := hlow a b hab
    simpa [hM0] using h0
  · exact hY₁' a b (by omega)

/-- Every maximal parabolic `{k}ᶜ` of type `A_l` is Lie-spherical for the symmetric double flag
variety over an algebraically closed field of characteristic zero. -/
theorem isLieSphericalDoubleFlag_A_compl_singleton (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (k : Fin (DynkinType.A l).rank) :
    (DynkinType.A l).IsLieSphericalDoubleFlag hl K ({k}ᶜ) := by
  by_cases h2m : 2 * (k.1 + 1) ≤ l + 1
  · exact isLieSphericalDoubleFlag_A_compl_of_two_mul_le l hl K k h2m
  · let σ : Equiv.Perm (Fin (DynkinType.A l).rank) := graphPermA l
    have hσ : σ ∈ (DynkinType.A l).diagramSymmetry :=
      DynkinType.mem_diagramSymmetry_iff.mpr (cartanMatrix_A_graphPermA l)
    let k' : Fin (DynkinType.A l).rank := σ k
    have hk_lt : k.1 < l := k.2
    have h2m' : 2 * (k'.1 + 1) ≤ l + 1 := by
      have hval : k'.1 = l - (k.1 + 1) := by
        let k0 : Fin l := k
        change (graphPermA l k0).1 = l - (k0.1 + 1)
        rw [graphPermA_apply, Fin.val_rev]
      omega
    have hk' := isLieSphericalDoubleFlag_A_compl_of_two_mul_le l hl K k' h2m'
    have himg : σ '' ({k'}ᶜ : Set (Fin (DynkinType.A l).rank)) = {k}ᶜ := by
      ext j
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hj ↦ ⟨σ j, fun h ↦ hj ?_, graphPermA_graphPermA l j⟩⟩
      · rintro ⟨x, hx, rfl⟩ h
        have h1 := congrArg σ h
        change σ (σ x) = k' at h1
        rw [show σ (σ x) = x from graphPermA_graphPermA l x] at h1
        exact hx h1
      · have h1 := congrArg σ h
        rw [show σ (σ j) = j from graphPermA_graphPermA l j,
          show σ k' = k from graphPermA_graphPermA l k] at h1
        exact h1
    rw [← himg]
    exact ((DynkinType.A l).isLieSphericalDoubleFlag_diagramSymmetry_iff hl K hσ ({k'}ᶜ)).mp hk'

/-- Concrete non-vacuity witness over `AlgebraicClosure ℚ`: the maximal parabolic `{0}ᶜ` of type
`A_1` is Lie-spherical for the symmetric double flag variety (`ℚ` itself is not algebraically
closed, so `isLieSphericalDoubleFlag_A_compl_singleton` is instantiated at
`AlgebraicClosure ℚ`). -/
theorem isLieSphericalDoubleFlag_A1_compl_zero_algClosureRat :
    (DynkinType.A 1).IsLieSphericalDoubleFlag (DynkinType.valid_A.mpr le_rfl)
      (AlgebraicClosure ℚ) ({(⟨0, Nat.zero_lt_one⟩ : Fin (DynkinType.A 1).rank)}ᶜ) :=
  isLieSphericalDoubleFlag_A_compl_singleton 1 (DynkinType.valid_A.mpr le_rfl)
    (AlgebraicClosure ℚ) ⟨0, Nat.zero_lt_one⟩

end TypeAWitness

/-! ### Part 2: Type `C_l` Classical Witnesses -/

section TypeCWitness

private theorem isLieSphericalDoubleFlag_C_of_w0_unip (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (J : Set (Fin (DynkinType.C l).rank))
    (hdeg_anti : ∀ a b : Fin (2 * l), a ≤ b → degC l J b ≤ degC l J a)
    (u : (classicalDatumC l hl).points K)
    (hpeel : ∀ Y : Matrix (Fin (2 * l)) (Fin (2 * l)) K,
      Y ∈ spCSubalgebra l K →
      (∀ r s : Fin (2 * l), degC l J r ≤ degC l J s → Y r s = 0) →
      (∀ a b : Fin (2 * l), a ≤ b → degC l J a = degC l J b →
        (toMatC u * Y * toMatC u⁻¹) a b = 0) →
      Y = 0) :
    (DynkinType.C l).IsLieSphericalDoubleFlag hl K J := by
  obtain ⟨w0, hw0⟩ := exists_w0C l hl K
  refine (classicalDatumC l hl).isLieSphericalDoubleFlag_of_nilradical_disjoint K
    (traceBilin_classicalDatumC_nondegenerate l hl K) J w0 (w0 * u) ?_
  intro (Y₁ : Matrix (Fin (2 * l)) (Fin (2 * l)) K) hY₁
    (Y₂ : Matrix (Fin (2 * l)) (Fin (2 * l)) K) hY₂ hsum
  obtain ⟨_, hY₁_deg⟩ := (mem_map_parabolicNilradical_C_iff l hl K J Y₁).mp hY₁
  obtain ⟨hY₂_sp, hY₂_deg⟩ := (mem_map_parabolicNilradical_C_iff l hl K J Y₂).mp hY₂
  obtain ⟨_, hsum_U⟩ := (mem_map_borelNilradical_C_iff l hl K _).mp hsum
  let M : Matrix (Fin (2 * l)) (Fin (2 * l)) K := toMatC u * Y₂ * toMatC u⁻¹
  have hfact : ∀ r s : Fin (2 * l), s ≤ r →
      (toMatCHom l hl K w0 * (Y₁ + M) * toMatCHom l hl K w0⁻¹) r s = 0 := by
    intro r s hrs
    have heq : toMatCHom l hl K w0 * (Y₁ + M) * toMatCHom l hl K w0⁻¹ =
        toMatC w0 * Y₁ * toMatC w0⁻¹ + toMatC (w0 * u) * Y₂ * toMatC (w0 * u)⁻¹ := by
      have hwu : toMatC (w0 * u) = toMatC w0 * toMatC u := rfl
      have hwui : toMatC (w0 * u)⁻¹ = toMatC u⁻¹ * toMatC w0⁻¹ := by rw [mul_inv_rev]; rfl
      rw [toMatCHom_apply, toMatCHom_apply, hwu, hwui]
      dsimp only [M]
      rw [mul_add, add_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact hsum_U r s hrs
  have hlow : ∀ a b : Fin (2 * l), a ≤ b → (Y₁ + M) a b = 0 := fun a b hab ↦
    entry_eq_zero_of_signedPerm_conj_strictUpper hw0 hfact
      (Fin.le_def.mpr (by simp only [involPerm_apply, revC_val]; omega))
  have hY₂_zero : Y₂ = 0 := hpeel Y₂ hY₂_sp hY₂_deg fun a b hab hdeg ↦ by
    have h0 := hlow a b hab
    rw [Matrix.add_apply, hY₁_deg a b (le_of_eq hdeg), zero_add] at h0
    exact h0
  refine ⟨?_, hY₂_zero⟩
  have hM0 : M = 0 := by simp [M, hY₂_zero]
  exact eq_zero_of_lower_and_deg hdeg_anti hY₁_deg fun a b hab ↦ by
    simpa [hM0] using hlow a b hab

/-- Over an algebraically closed field `K` of characteristic zero, node `1` (`{⟨0, _⟩}ᶜ`) of
type `C_l` is Lie-spherical for the symmetric double flag variety. -/
theorem isLieSphericalDoubleFlag_C_compl_zero (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (DynkinType.C l).IsLieSphericalDoubleFlag hl K
      ({⟨0, by have := DynkinType.valid_C.mp hl; change 0 < l; omega⟩}ᶜ) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let J : Set (Fin (DynkinType.C l).rank) := {⟨0, by change 0 < l; omega⟩}ᶜ
  let e0 : Fin (2 * l) := ⟨0, by omega⟩
  let e1 : Fin (2 * l) := ⟨1, by omega⟩
  let e2 : Fin (2 * l) := ⟨2 * l - 2, by omega⟩
  let e3 : Fin (2 * l) := ⟨2 * l - 1, by omega⟩
  have hr0 : revC l e0 = e3 := Fin.ext (by simp only [e0, e3, revC_val]; omega)
  have hr1 : revC l e1 = e2 := Fin.ext (by simp only [e1, e2, revC_val]; omega)
  have hr3 : revC l e3 = e0 := Fin.ext (by simp only [e0, e3, revC_val]; omega)
  obtain ⟨gS, hgS⟩ := exists_shortRootExpC l hl K e1 e0
    (Fin.ne_of_val_ne (by dsimp [e1, e0]; omega))
    (Fin.ne_of_val_ne (by simp only [e1, e0, revC_val]; omega)) 1
  obtain ⟨gL, hgL⟩ := exists_longRootExpC l hl K e3 1
  have hs0 : sgnC l K e0 = 1 := by change (if e0.1 < l then (1 : K) else -1) = 1; simp [e0]; omega
  have hs1 : sgnC l K e1 = 1 := by change (if e1.1 < l then (1 : K) else -1) = 1; simp [e1]; omega
  have hs3 : sgnC l K e3 = -1 := by
    change (if e3.1 < l then (1 : K) else -1) = -1
    have hnot : ¬(e3.1 < l) := by dsimp [e3]; omega
    simp only [eq_false hnot, ↓reduceIte]
  rw [one_smul, hs1, hs0, mul_one, one_smul, hr0, hr1] at hgS
  rw [one_smul, hr3] at hgL
  let U : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    1 + Matrix.single e1 e0 1 - Matrix.single e3 e2 1 + Matrix.single e3 e0 1
  let V : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    1 - Matrix.single e1 e0 1 + Matrix.single e3 e2 1 - Matrix.single e3 e0 1
  have hne : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e0 ≠ e3 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact Fin.ne_of_val_ne (by dsimp [e0, e1, e2, e3]; omega)
  have hU_eq : toMatC (gS * gL) = U := by
    change toMatC gS * toMatC gL = U
    rw [hgS, hgL]
    simp only [U, add_mul, mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one,
      matrix_single_mul_single, eq_false hne.2.2.1, eq_false hne.2.2.2.2.2,
      ↓reduceIte, add_zero, sub_zero]
    abel
  have hUV : U * V = 1 := by
    dsimp only [U, V]
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      matrix_single_mul_single, eq_false hne.1, eq_false hne.2.2.1,
      eq_false hne.2.2.2.1.symm, eq_false hne.2.2.2.2.2,
      ↓reduceIte, add_zero, sub_zero]
    abel
  have hV_eq : toMatC (gS * gL)⁻¹ = V := by
    rw [← toMatCHom_apply l hl K]
    exact map_inv_eq_of_mul_eq_one (toMatCHom l hl K)
      (by rw [toMatCHom_apply]; exact hU_eq) hUV
  refine isLieSphericalDoubleFlag_C_of_w0_unip l hl K J (fun a b hab ↦ ?_) (gS * gL) ?_
  · rw [degC_compl_singleton_zero l hl, degC_compl_singleton_zero l hl]
    split_ifs <;> omega
  · intro Y hY_sp hY_deg hM
    rw [hU_eq, hV_eq] at hM
    have hY_row : ∀ r s : Fin (2 * l), r ≠ e0 → s ≠ e3 → Y r s = 0 := fun r s hr hs ↦ by
      apply hY_deg
      rw [degC_compl_singleton_zero l hl, degC_compl_singleton_zero l hl]
      have hr' : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
      have hs' : s.1 ≠ 2 * l - 1 := fun h ↦ hs (Fin.ext h)
      split_ifs <;> omega
    have hY00 : Y e0 e0 = 0 := hY_deg e0 e0 le_rfl
    have hUY : ∀ a x : Fin (2 * l), a = e0 ∨ a = e1 →
        (U * Y) a x = Y a x + (if a = e1 then Y e0 x else 0) := by
      intro a x ha
      dsimp only [U]
      simp only [add_mul, sub_mul, Matrix.add_apply, Matrix.sub_apply,
        single_mul_apply, one_mul]
      rcases ha with rfl | rfl
      · simp [hne.1, hne.2.2.1]
      · simp [hne.2.2.2.2.1]
    have hMV : ∀ a b : Fin (2 * l),
        (U * Y * V) a b = (U * Y) a b -
          (if b = e0 then (U * Y) a e1 + (U * Y) a e3 else 0) +
          (if b = e2 then (U * Y) a e3 else 0) := by
      intro a b
      dsimp only [V]
      simp only [mul_add, mul_sub, Matrix.add_apply, Matrix.sub_apply,
        mul_single_apply, mul_one]
      split_ifs <;> ring
    have hY0_mid : ∀ b : Fin (2 * l), 1 ≤ b.1 → b.1 < 2 * l - 2 → Y e0 b = 0 := by
      intro b hb1 hb2
      have h0 := hM e1 b (Fin.le_def.mpr hb1) (by
        rw [degC_compl_singleton_zero l hl, degC_compl_singleton_zero l hl]
        dsimp [e1]; split_ifs <;> omega)
      rw [hMV, hUY e1 b (Or.inr rfl)] at h0
      have hb0 : b ≠ e0 := Fin.ne_of_val_ne (by dsimp [e0]; omega)
      have hbe2 : b ≠ e2 := Fin.ne_of_val_ne (by dsimp [e2]; omega)
      have hbe3 : b ≠ e3 := Fin.ne_of_val_ne (by dsimp [e3]; omega)
      simp only [eq_false hb0, eq_false hbe2, ↓reduceIte, sub_zero, add_zero,
        hY_row e1 b hne.1.symm hbe3, zero_add] at h0
      exact h0
    have hY01 : Y e0 e1 = 0 := hY0_mid e1 le_rfl (by dsimp [e1]; omega)
    have hY03 : Y e0 e3 = 0 := by
      have h0 := hM e0 e0 le_rfl rfl
      rw [hMV, hUY e0 e0 (Or.inl rfl), hUY e0 e1 (Or.inl rfl), hUY e0 e3 (Or.inl rfl)] at h0
      simp only [eq_false hne.1, eq_false hne.2.1, ↓reduceIte, add_zero,
        hY00, hY01, zero_sub, zero_add] at h0
      exact neg_eq_zero.mp h0
    have hY13 : Y e1 e3 = Y e0 e2 := by
      have h := (mem_spCSubalgebra_iff l K Y).mp hY_sp e1 e3
      rw [hr3, hr1, hs1, hs3] at h
      linear_combination h
    have hY02 : Y e0 e2 = 0 := by
      have h0 := hM e1 e2 (Fin.le_def.mpr (by dsimp [e1, e2]; omega)) (by
        rw [degC_compl_singleton_zero l hl, degC_compl_singleton_zero l hl]
        dsimp [e1, e2]; split_ifs <;> omega)
      rw [hMV, hUY e1 e2 (Or.inr rfl), hUY e1 e3 (Or.inr rfl)] at h0
      simp only [eq_false hne.2.1.symm, ↓reduceIte, sub_zero,
        hY_row e1 e2 hne.1.symm hne.2.2.2.2.2, hY03, hY13, zero_add, add_zero] at h0
      have h2 : (2 : K) * Y e0 e2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hY0_all : ∀ s : Fin (2 * l), Y e0 s = 0 := fun s ↦ by
      by_cases hs0 : s = e0
      · subst hs0; exact hY00
      · by_cases hs2 : s = e2
        · subst hs2; exact hY02
        · by_cases hs3 : s = e3
          · subst hs3; exact hY03
          · exact hY0_mid s (by have : s.1 ≠ 0 := fun h ↦ hs0 (Fin.ext h); omega)
              (by
                have h2 : s.1 ≠ 2 * l - 2 := fun h ↦ hs2 (Fin.ext h)
                have h3 : s.1 ≠ 2 * l - 1 := fun h ↦ hs3 (Fin.ext h)
                omega)
    ext r s
    rw [Matrix.zero_apply]
    by_cases hr : r = e0
    · subst hr; exact hY0_all s
    · by_cases hs : s = e3
      · subst hs
        have h := (mem_spCSubalgebra_iff l K Y).mp hY_sp r e3
        rw [hr3, hY0_all (revC l r), mul_zero, add_zero] at h
        have hsgn : sgnC l K r ≠ 0 := fun hz ↦ by
          have hsq := sgnC_mul_self l K r; rw [hz, zero_mul] at hsq; exact zero_ne_one hsq
        exact (mul_eq_zero.mp h).resolve_left hsgn
      · exact hY_row r s hr hs

/-- Over an algebraically closed field `K` of characteristic zero, node `l` (`{⟨l - 1, _⟩}ᶜ`) of
type `C_l` is Lie-spherical for the symmetric double flag variety. -/
theorem isLieSphericalDoubleFlag_C_compl_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (DynkinType.C l).IsLieSphericalDoubleFlag hl K
      ({⟨l - 1, by have := DynkinType.valid_C.mp hl; change l - 1 < l; omega⟩}ᶜ) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let J : Set (Fin (DynkinType.C l).rank) := {⟨l - 1, by change l - 1 < l; omega⟩}ᶜ
  let N : Fin l → Matrix (Fin (2 * l)) (Fin (2 * l)) K := fun i ↦
    Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨i.1, by omega⟩ 1
  have hN_supp : ∀ i r s, ¬(l ≤ r.1 ∧ ¬(l ≤ s.1)) → N i r s = 0 := fun i r s hrs ↦ by
    dsimp only [N]
    rw [Matrix.single_apply]
    have hnot : ¬((⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) = r ∧
        (⟨i.1, by omega⟩ : Fin (2 * l)) = s) := by
      rintro ⟨rfl, rfl⟩; exact hrs ⟨by dsimp; omega, by dsimp; omega⟩
    simp only [eq_false hnot, ↓reduceIte]
  obtain ⟨u, hu, hui⟩ := exists_prod_unip_block (toMatCHom l hl K) (fun r ↦ l ≤ r.1) N
    hN_supp fun i ↦ by
      obtain ⟨g, hg⟩ := exists_longRootExpC l hl K ⟨2 * l - 1 - i.1, by omega⟩ 1
      refine ⟨g, ?_⟩
      rw [toMatCHom_apply, hg, one_smul]
      congr 1; dsimp only [N]
      have hr : revC l ⟨2 * l - 1 - i.1, by omega⟩ = ⟨i.1, by omega⟩ :=
        Fin.ext (by simp only [revC_val]; omega)
      rw [hr]
  let L : Matrix (Fin (2 * l)) (Fin (2 * l)) K := ∑ i : Fin l, N i
  have hL_supp : ∀ r s : Fin (2 * l), ¬(l ≤ r.1 ∧ s.1 < l) → L r s = 0 :=
    fun r s hrs ↦ by
    dsimp only [L]; rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hN_supp i r s (by omega)
  refine isLieSphericalDoubleFlag_C_of_w0_unip l hl K J (fun a b hab ↦ ?_) u ?_
  · rw [degC_compl_singleton_last l hl, degC_compl_singleton_last l hl]
    split_ifs <;> omega
  · intro Y _ hY_deg hM
    have hu' : toMatC u = 1 + L := by rw [← toMatCHom_apply l hl K]; exact hu
    have hui' : toMatC u⁻¹ = 1 - L := by rw [← toMatCHom_apply l hl K]; exact hui
    rw [hu', hui'] at hM
    ext r s
    rw [Matrix.zero_apply]
    by_cases hrs : ¬(r.1 < l ∧ l ≤ s.1)
    · exact hY_deg r s (by
        rw [degC_compl_singleton_last l hl, degC_compl_singleton_last l hl]
        split_ifs <;> omega)
    · push Not at hrs
      obtain ⟨hr, hs⟩ := hrs
      rcases le_total (r.1 + s.1) (2 * l - 1) with hle | hge
      · let b : Fin (2 * l) := revC l s
        have hb : b.1 < l := by simp only [b, revC_val]; omega
        have hrb : r ≤ b := Fin.le_def.mpr (by simp only [b, revC_val]; omega)
        have h0 := hM r b hrb (by
          rw [degC_compl_singleton_last l hl, degC_compl_singleton_last l hl]
          simp only [eq_true hr, eq_true hb, ↓reduceIte])
        have hMb : ((1 + L) * Y * (1 - L)) r b = -Y r s := by
          rw [mul_sub, Matrix.mul_one, add_mul, Matrix.one_mul, add_mul,
            Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
          have hLY : ∀ x, (L * Y) r x = 0 := fun x ↦ by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by rw [hL_supp r c (by omega), zero_mul]
          have hLYL : (L * Y * L) r b = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by rw [hLY c, zero_mul]
          have hYrb : Y r b = 0 := hY_deg r b (by
            rw [degC_compl_singleton_last l hl, degC_compl_singleton_last l hl]
            simp only [eq_true hr, eq_true hb, ↓reduceIte]; exact le_rfl)
          have hYL : (Y * L) r b = Y r s := by
            dsimp only [L]
            rw [Matrix.mul_sum, Matrix.sum_apply, Finset.sum_eq_single (⟨b.1, hb⟩ : Fin l)]
            · dsimp only [N]; rw [mul_single_apply, mul_one]
              have hse : (⟨2 * l - 1 - b.1, by omega⟩ : Fin (2 * l)) = s :=
                Fin.ext (by simp only [b, revC_val]; omega)
              simp only [Fin.eta, ↓reduceIte, hse]
            · intro i _ hi
              dsimp only [N]; rw [mul_single_apply]
              have hne : b ≠ ⟨i.1, by omega⟩ :=
                fun h ↦ hi (Fin.ext (congrArg Fin.val h).symm)
              simp only [eq_false hne, ↓reduceIte]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hYrb, hLY b, hYL, hLYL]
          ring
        rw [hMb] at h0
        exact neg_eq_zero.mp h0
      · let a : Fin (2 * l) := revC l r
        have ha : ¬(a.1 < l) := by simp only [a, revC_val]; omega
        have hs' : ¬(s.1 < l) := by omega
        have has : a ≤ s := Fin.le_def.mpr (by simp only [a, revC_val]; omega)
        have h0 := hM a s has (by
          rw [degC_compl_singleton_last l hl, degC_compl_singleton_last l hl]
          simp only [eq_false ha, eq_false hs', ↓reduceIte])
        have hMa : ((1 + L) * Y * (1 - L)) a s = Y r s := by
          rw [mul_sub, Matrix.mul_one, add_mul, Matrix.one_mul, add_mul,
            Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
          have hYL : (Y * L) a s = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by rw [hL_supp c s (by omega), mul_zero]
          have hLYL : (L * Y * L) a s = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun c _ ↦ by rw [hL_supp c s (by omega), mul_zero]
          have hYas : Y a s = 0 := hY_deg a s (by
            rw [degC_compl_singleton_last l hl, degC_compl_singleton_last l hl]
            simp only [eq_false ha, eq_false hs', ↓reduceIte]; exact le_rfl)
          have hLY : (L * Y) a s = Y r s := by
            dsimp only [L]
            rw [Matrix.sum_mul, Matrix.sum_apply, Finset.sum_eq_single (⟨r.1, hr⟩ : Fin l)]
            · dsimp only [N]; rw [single_mul_apply, one_mul]
              have hae : a = ⟨2 * l - 1 - r.1, by omega⟩ :=
                Fin.ext (by simp only [a, revC_val])
              simp only [eq_true hae, ↓reduceIte, Fin.eta]
            · intro i _ hi
              dsimp only [N]; rw [single_mul_apply]
              have hne : a ≠ ⟨2 * l - 1 - i.1, by omega⟩ := fun h ↦
                hi (Fin.ext (by
                  have := congrArg Fin.val h; simp only [a, revC_val] at this; dsimp at this ⊢
                  omega))
              simp only [eq_false hne, ↓reduceIte]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hYas, hLY, hYL, hLYL]
          ring
        rw [hMa] at h0
        exact h0

end TypeCWitness

end TauCeti.DynkinType
