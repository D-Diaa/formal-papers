module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Harish-Chandra Discrete Series Exhaustion on `U(p, q)`

This module formalizes Harish-Chandra's discrete-series uniqueness and exhaustion theorems on the
indefinite unitary group $U(p, q)$ ($1 \le p + q$) restricted to its compact elliptic maximal torus
$T \simeq U(1)^{p+q} \subset U(p) \times U(q)$, following Harish-Chandra (1966), *Discrete series
for semisimple Lie groups. II. Explicit determination of the characters*, Acta Math. **116**,
1-111, Theorems 13 and 16, and A. W. Knapp (1986), *Representation Theory of Semisimple Groups:
An Overview Based on Examples*, Princeton Math. Ser. 36, Princeton Univ. Press, Theorems 9.20 and
12.21.

## Main declarations

* **Compact vs. full Weyl group coset index**: `embedCompactWeyl`, `compactWeylHom`,
  `IsBlockPreserving`, `sign_embedCompact`, `isBlock_range`, `card_blockSubgroup`,
  `weylCoset_index`, `choose_pos_weyl`.
* **Shifted Harish-Chandra lattice and chamber combinatorics**: `twoRhoG`, `IsHCParity`,
  `IsRegularHC`, `IsCompactDominant`, `IsChamberParam`, `actPermParam`, `actCompactParam`,
  `unique_compactSort`, `pSubsets`, `shufOfSub`, `orbitChambers`, `card_orbitChambers`.
* **Regular elliptic torus, Weyl denominator, and character formula**: `IsRegularTorus`,
  `IsUnitTorus`, `weylDenom`, `weylDenom_nonzero`, `weylDenom_perm`, `hcUnitarySign`, `hcExp`,
  `torusMonom`, `hcNumerator`, `hcRegChar`, `chamberSign`, `hcTrueChar`, `regChar_torus`,
  `trueChar_param`, `tempered_trueChar`.
* **Harish-Chandra orthogonality and uniqueness**: `altCharInner`, `altInner_self`,
  `altInner_orthog`, `unique_regChar`, `unique_trueChar`, `InfCharMatch`, `infChar_perm`,
  `casimirSum`, `casimirSum_eq`.
* **Low-rank verifications and sharpness**: concrete ground instances and sharpness
  counterexamples on $U(1, 1)$ and $U(2, 1)$.
-/

namespace RepresentationTheory.RealReductive.UnitaryDiscreteExhaustion

open Nat (choose)

/-! ### 1. Block-Preserving Subgroup `Perm (Fin p) × Perm (Fin q)` in `Perm (Fin (p + q))` -/

/-- Blockwise embedding of `Perm (Fin p) × Perm (Fin q)` into `Perm (Fin (p + q))`. -/
def embedCompactWeyl (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr u v)

/-- Identity compact Weyl elements embed to `1` in `Perm (Fin (p + q))`. -/
@[scoped simp] theorem embedCompact_one (p q : ℕ) : embedCompactWeyl p q 1 1 = 1 :=
  Equiv.ext fun i => by simp [embedCompactWeyl]

/-- Blockwise multiplication law for `embedCompactWeyl`. -/
theorem embedCompact_mul (p q : ℕ) (u₁ u₂ : Equiv.Perm (Fin p)) (v₁ v₂ : Equiv.Perm (Fin q)) :
    embedCompactWeyl p q (u₁ * u₂) (v₁ * v₂) =
      embedCompactWeyl p q u₁ v₁ * embedCompactWeyl p q u₂ v₂ :=
  Equiv.ext fun i => by simp [embedCompactWeyl, Equiv.Perm.mul_apply]

/-- Blockwise inversion law for `embedCompactWeyl` expressed via `.symm`. -/
theorem embedCompact_symm (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q)) :
    (embedCompactWeyl p q u v).symm = embedCompactWeyl p q u.symm v.symm := by
  have hu : u * u.symm = 1 := Equiv.ext fun a => Equiv.apply_symm_apply u a
  have hv : v * v.symm = 1 := Equiv.ext fun b => Equiv.apply_symm_apply v b
  have hmul := (embedCompact_mul p q u u.symm v v.symm).symm
  rw [hu, hv, embedCompact_one] at hmul
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- Group homomorphism from `Perm (Fin p) × Perm (Fin q)` into `Perm (Fin (p + q))`. -/
def compactWeylHom (p q : ℕ) :
    Equiv.Perm (Fin p) × Equiv.Perm (Fin q) →* Equiv.Perm (Fin (p + q)) where
  toFun w := embedCompactWeyl p q w.1 w.2
  map_one' := embedCompact_one p q
  map_mul' w₁ w₂ := embedCompact_mul p q w₁.1 w₂.1 w₁.2 w₂.2

/-- Evaluation of `compactWeylHom` on a pair of block permutations. -/
@[scoped simp] theorem compactHom_apply (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    compactWeylHom p q w = embedCompactWeyl p q w.1 w.2 := rfl

/-- Action of `embedCompactWeyl` on the `U(p)` block `Fin.castAdd q i`. -/
@[scoped simp] theorem embed_castAdd (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (i : Fin p) : embedCompactWeyl p q u v (Fin.castAdd q i) = Fin.castAdd q (u i) := by
  simp [embedCompactWeyl, finSumFinEquiv_apply_left]

/-- Action of `embedCompactWeyl` on the `U(q)` block `Fin.natAdd p j`. -/
@[scoped simp] theorem embed_natAdd (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (j : Fin q) : embedCompactWeyl p q u v (Fin.natAdd p j) = Fin.natAdd p (v j) := by
  simp [embedCompactWeyl, finSumFinEquiv_apply_right]

/-- The compact Weyl group embedding `compactWeylHom p q` is injective. -/
theorem compactHom_inj (p q : ℕ) : Function.Injective (compactWeylHom p q) := by
  intro w₁ w₂ hw
  ext i
  · have h₁ := congrArg (fun g => g (Fin.castAdd q i)) hw
    simp only [compactHom_apply, embed_castAdd] at h₁
    exact congrArg Fin.val (Fin.castAdd_injective p q h₁)
  · have h₂ := congrArg (fun g => g (Fin.natAdd p i)) hw
    simp only [compactHom_apply, embed_natAdd] at h₂
    exact congrArg Fin.val (Fin.natAdd_injective q p h₂)

/-- Predicate asserting that `w` preserves the `U(p)` block `{0, ..., p - 1}`. -/
def IsBlockPreserving (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Prop :=
  ∀ i : Fin (p + q), i.val < p ↔ (w i).val < p

/-- Decidable instance for `IsBlockPreserving`. -/
scoped instance instDecBlock (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    Decidable (IsBlockPreserving p q w) :=
  inferInstanceAs (Decidable (∀ i : Fin (p + q), i.val < p ↔ (w i).val < p))

/-- Every compact Weyl permutation preserves the `U(p)` and `U(q)` index blocks. -/
theorem isBlock_embed (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q)) :
    IsBlockPreserving p q (embedCompactWeyl p q u v) := by
  intro i
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  cases s with
  | inl a => simp [finSumFinEquiv_apply_left, embed_castAdd, a.isLt, (u a).isLt]
  | inr b => simp [finSumFinEquiv_apply_right, embed_natAdd]

/-- Exact subgroup characterization: `IsBlockPreserving p q w` iff `w ∈ range (compactWeylHom)`. -/
theorem isBlock_range (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    IsBlockPreserving p q w ↔ w ∈ Set.range (compactWeylHom p q) := by
  refine ⟨fun hbw => ?_, fun ⟨⟨u, v⟩, hw⟩ => hw ▸ isBlock_embed p q u v⟩
  have hge : ∀ b : Fin q, p ≤ (w (Fin.natAdd p b)).val := fun b =>
    not_lt.mp fun hlt => by
      have hb := (hbw (Fin.natAdd p b)).mpr hlt
      simp at hb
  let fL : Fin p → Fin p := fun a => ⟨(w (Fin.castAdd q a)).val, (hbw (Fin.castAdd q a)).mp a.isLt⟩
  have hinjL : Function.Injective fL := fun a₁ a₂ h => by
    have hv := congrArg Fin.val h
    dsimp [fL] at hv
    exact Fin.castAdd_injective p q (w.injective (Fin.ext hv))
  let fR : Fin q → Fin q := fun b =>
    ⟨(w (Fin.natAdd p b)).val - p, by
      have h1 := hge b
      have h2 := (w (Fin.natAdd p b)).isLt
      omega⟩
  have hinjR : Function.Injective fR := fun b₁ b₂ h => by
    have hv := congrArg Fin.val h
    dsimp [fR] at hv
    have h1 := hge b₁
    have h2 := hge b₂
    exact Fin.natAdd_injective q p (w.injective (Fin.ext (by omega)))
  let u : Equiv.Perm (Fin p) := Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hinjL)
  let v : Equiv.Perm (Fin q) := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hinjR)
  refine ⟨(u, v), Equiv.ext fun i => ?_⟩
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  cases s with
  | inl a => simp [compactHom_apply, finSumFinEquiv_apply_left, embed_castAdd, u, fL]
  | inr b =>
    apply Fin.ext
    have h1 := hge b
    simp only [compactHom_apply, finSumFinEquiv_apply_right, embed_natAdd, Fin.val_natAdd]
    change p + (fR b).val = (w (Fin.natAdd p b)).val
    dsimp [fR]
    omega

/-- Sign multiplicativity of `embedCompactWeyl`. -/
theorem sign_embedCompact (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (embedCompactWeyl p q u v) = Equiv.Perm.sign u * Equiv.Perm.sign v := by
  rw [embedCompactWeyl, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem card_compactProd (p q : ℕ) :
    Fintype.card (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) = p.factorial * q.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Cardinality `p! * q!` of the embedded compact Weyl subgroup `{w // IsBlockPreserving p q w}`. -/
theorem card_blockSubgroup (p q : ℕ) :
    Fintype.card {w : Equiv.Perm (Fin (p + q)) // IsBlockPreserving p q w} =
      p.factorial * q.factorial := by
  have hbij : Function.Bijective (fun x : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) =>
      (⟨compactWeylHom p q x, isBlock_embed p q x.1 x.2⟩ :
        {w : Equiv.Perm (Fin (p + q)) // IsBlockPreserving p q w})) :=
    ⟨fun x₁ x₂ h => compactHom_inj p q (congrArg Subtype.val h), fun ⟨w, hw⟩ => by
      obtain ⟨x, hx⟩ := (isBlock_range p q w).mp hw
      exact ⟨x, Subtype.ext hx⟩⟩
  rw [← Fintype.card_of_bijective hbij, card_compactProd]

/-- Exact coset index identity `|W_G| = |W_K| * choose (p + q) p` on `U(p, q)`. -/
theorem weylCoset_index (p q : ℕ) :
    (p + q).factorial = p.factorial * q.factorial * choose (p + q) p ∧
      Fintype.card (Equiv.Perm (Fin (p + q))) =
        Fintype.card {w : Equiv.Perm (Fin (p + q)) // IsBlockPreserving p q w} *
          choose (p + q) p := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
  rw [Nat.add_sub_cancel_left] at h
  have hfac : (p + q).factorial = p.factorial * q.factorial * choose (p + q) p := by linarith
  refine ⟨hfac, ?_⟩
  rw [Fintype.card_perm, Fintype.card_fin, card_blockSubgroup, hfac]

/-- Positivity of the discrete-series chamber count `1 ≤ choose (p + q) p`. -/
theorem choose_pos_weyl (p q : ℕ) : 1 ≤ choose (p + q) p :=
  Nat.choose_pos (Nat.le_add_right p q)

/-! ### 2. Shifted Harish-Chandra Lattice `X*(T) + ρ_G`, Regularity, and `W_K`-Chambers -/

/-- Twice the standard half-sum `ρ_G` of positive roots: `2 ρ_G(i) = (p + q - 1) - 2 i`. -/
def twoRhoG (p q : ℕ) (i : Fin (p + q)) : ℤ := (p + q : ℤ) - 1 - 2 * (i.val : ℤ)

/-- `twoRhoG p q` is strictly decreasing across `Fin (p + q)`. -/
theorem twoRho_anti (p q : ℕ) : StrictAnti (twoRhoG p q) := fun i j hij => by
  have hlt : (i.val : ℤ) < (j.val : ℤ) := Int.ofNat_lt.mpr hij
  dsimp [twoRhoG]
  omega

/-- Shifted Harish-Chandra parity condition `lam2 ∈ 2(X*(T) + ρ_G)`. -/
def IsHCParity (p q : ℕ) (lam2 : Fin (p + q) → ℤ) : Prop :=
  ∀ i : Fin (p + q), lam2 i % 2 = ((p + q : ℤ) - 1) % 2

/-- Decidable instance for `IsHCParity`. -/
scoped instance instDecParity (p q : ℕ) (lam2 : Fin (p + q) → ℤ) :
    Decidable (IsHCParity p q lam2) :=
  inferInstanceAs (Decidable (∀ i : Fin (p + q), lam2 i % 2 = ((p + q : ℤ) - 1) % 2))

/-- `twoRhoG p q` satisfies `IsHCParity`. -/
theorem parity_twoRho (p q : ℕ) : IsHCParity p q (twoRhoG p q) := fun i => by
  dsimp [twoRhoG]
  omega

/-- Equivalent characterization of `IsHCParity` via evenness of `lam2 i + (p + q - 1)`. -/
theorem parity_iff_even (p q : ℕ) (lam2 : Fin (p + q) → ℤ) :
    IsHCParity p q lam2 ↔ ∀ i : Fin (p + q), Even (lam2 i + ((p + q : ℤ) - 1)) := by
  refine ⟨fun hp i => ?_, fun he i => ?_⟩
  · have hi := hp i
    rw [Int.even_iff]
    omega
  · have hi := Int.even_iff.mp (he i)
    omega

/-- Under `IsHCParity`, `lam2 i - twoRhoG p q j` is even for all `i, j`. -/
theorem even_sub_rho (p q : ℕ) {lam2 : Fin (p + q) → ℤ} (hp : IsHCParity p q lam2)
    (i j : Fin (p + q)) : Even (lam2 i - twoRhoG p q j) := by
  have hi := hp i
  rw [twoRhoG, Int.even_iff]
  omega

/-- Harish-Chandra regularity predicate (`Function.Injective lam2`). -/
def IsRegularHC (p q : ℕ) (lam2 : Fin (p + q) → ℤ) : Prop := Function.Injective lam2

/-- Decidable instance for `IsRegularHC`. -/
scoped instance instDecRegular (p q : ℕ) (lam2 : Fin (p + q) → ℤ) :
    Decidable (IsRegularHC p q lam2) := inferInstanceAs (Decidable (Function.Injective lam2))

/-- `twoRhoG p q` is Harish-Chandra regular. -/
theorem regular_twoRho (p q : ℕ) : IsRegularHC p q (twoRhoG p q) := (twoRho_anti p q).injective

/-- Compact `W_K`-dominance: strictly decreasing on the `U(p)` block and on the `U(q)` block. -/
def IsCompactDominant (p q : ℕ) (lam2 : Fin (p + q) → ℤ) : Prop :=
  (∀ i j : Fin (p + q), i.val < j.val → j.val < p → lam2 j < lam2 i) ∧
    (∀ i j : Fin (p + q), p ≤ i.val → i.val < j.val → lam2 j < lam2 i)

/-- Decidable instance for `IsCompactDominant`. -/
scoped instance instDecDom (p q : ℕ) (lam2 : Fin (p + q) → ℤ) :
    Decidable (IsCompactDominant p q lam2) :=
  inferInstanceAs (Decidable
    ((∀ i j : Fin (p + q), i.val < j.val → j.val < p → lam2 j < lam2 i) ∧
      (∀ i j : Fin (p + q), p ≤ i.val → i.val < j.val → lam2 j < lam2 i)))

/-- Combined discrete-series chamber predicate: parity, regularity, and `W_K`-dominance. -/
def IsChamberParam (p q : ℕ) (lam2 : Fin (p + q) → ℤ) : Prop :=
  IsHCParity p q lam2 ∧ IsRegularHC p q lam2 ∧ IsCompactDominant p q lam2

/-- Decidable instance for `IsChamberParam`. -/
scoped instance instDecChamber (p q : ℕ) (lam2 : Fin (p + q) → ℤ) :
    Decidable (IsChamberParam p q lam2) :=
  inferInstanceAs
    (Decidable (IsHCParity p q lam2 ∧ IsRegularHC p q lam2 ∧ IsCompactDominant p q lam2))

/-- `twoRhoG p q` is a valid `W_K`-dominant regular Harish-Chandra chamber parameter. -/
theorem chamber_twoRho (p q : ℕ) : IsChamberParam p q (twoRhoG p q) :=
  ⟨parity_twoRho p q, regular_twoRho p q,
    ⟨fun _ _ hij _ => twoRho_anti p q hij, fun _ _ _ hij => twoRho_anti p q hij⟩⟩

/-- Left action of `Perm (Fin n)` on weight tuples `(w · lam2)_i = lam2(w⁻¹ i)` via `.symm`. -/
def actPermParam {n : ℕ} (w : Equiv.Perm (Fin n)) (lam2 : Fin n → ℤ) : Fin n → ℤ :=
  fun i => lam2 (w.symm i)

/-- Identity law for `actPermParam`. -/
@[scoped simp] theorem actPerm_one {n : ℕ} (lam2 : Fin n → ℤ) : actPermParam 1 lam2 = lam2 := rfl

/-- Associativity `(w₁ * w₂) · lam2 = w₁ · (w₂ · lam2)` for `actPermParam`. -/
theorem actPerm_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) (lam2 : Fin n → ℤ) :
    actPermParam (w₁ * w₂) lam2 = actPermParam w₁ (actPermParam w₂ lam2) := rfl

/-- Left action of `W_K = Perm (Fin p) × Perm (Fin q)` on twice-weight tuples. -/
def actCompactParam (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) : Fin (p + q) → ℤ :=
  actPermParam (embedCompactWeyl p q u v) lam2

/-- Action of `actCompactParam` on the `U(p)` block. -/
@[scoped simp] theorem actCompact_left (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) (a : Fin p) :
    actCompactParam p q u v lam2 (Fin.castAdd q a) = lam2 (Fin.castAdd q (u.symm a)) := by
  simp [actCompactParam, actPermParam, embedCompact_symm]

/-- Action of `actCompactParam` on the `U(q)` block. -/
@[scoped simp] theorem actCompact_right (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) (b : Fin q) :
    actCompactParam p q u v lam2 (Fin.natAdd p b) = lam2 (Fin.natAdd p (v.symm b)) := by
  simp [actCompactParam, actPermParam, embedCompact_symm]

private theorem strictMono_of_anti_comp {m k : ℕ} {base : Fin k → ℤ} (hbase : StrictAnti base)
    (emb : Fin m ↪ Fin k) (hanti : StrictAnti (base ∘ emb)) : StrictMono emb := fun a b hab => by
  by_contra hnot
  rcases lt_or_eq_of_le (not_lt.mp hnot) with hba | heq
  · exact lt_asymm (hanti hab) (hbase hba)
  · exact hab.ne (emb.injective heq.symm)

private theorem perm_eq_one_of_strictAnti {m : ℕ} {f : Fin m → ℤ} (hf : StrictAnti f)
    {u : Equiv.Perm (Fin m)} (hu : StrictAnti (fun a => f (u.symm a))) : u = 1 := by
  have hmono : StrictMono u.symm := strictMono_of_anti_comp hf u.symm.toEmbedding hu
  let iso : Fin m ≃o Fin m := { toEquiv := u.symm, map_rel_iff' := fun {_ _} => hmono.le_iff_le }
  have hiso : iso = OrderIso.refl (Fin m) := Subsingleton.elim iso (OrderIso.refl (Fin m))
  refine Equiv.ext fun a => ?_
  have ha : u (u.symm a) = u a := congrArg u (congrFun (congrArg DFunLike.coe hiso) a)
  rw [Equiv.apply_symm_apply] at ha
  exact ha.symm

private theorem fin_eq_natAdd {p q : ℕ} (i : Fin (p + q)) (hpi : p ≤ i.val) :
    i = Fin.natAdd p ⟨i.val - p, by omega⟩ := Fin.ext (Nat.add_sub_of_le hpi).symm

/-- **Compact Chamber Sorting and Uniqueness**: every regular parameter `lam2` admits a unique
compact Weyl element `(u, v) ∈ W_K` sorting its blocks into `W_K`-dominance. -/
theorem unique_compactSort (p q : ℕ) {lam2 : Fin (p + q) → ℤ} (hreg : IsRegularHC p q lam2) :
    ∃! w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      IsCompactDominant p q (actCompactParam p q w.1 w.2 lam2) := by
  let fL : Fin p → ℤ := fun a => lam2 (Fin.castAdd q a)
  let fR : Fin q → ℤ := fun b => lam2 (Fin.natAdd p b)
  let sL : Equiv.Perm (Fin p) := Tuple.sort (fun a => OrderDual.toDual (fL a))
  let sR : Equiv.Perm (Fin q) := Tuple.sort (fun b => OrderDual.toDual (fR b))
  have haL : StrictAnti (fL ∘ sL) :=
    (show Antitone (fL ∘ sL) from fun _ _ h =>
      Tuple.monotone_sort (fun a => OrderDual.toDual (fL a)) h).strictAnti_of_injective
      ((hreg.comp (Fin.castAdd_injective p q)).comp sL.injective)
  have haR : StrictAnti (fR ∘ sR) :=
    (show Antitone (fR ∘ sR) from fun _ _ h =>
      Tuple.monotone_sort (fun b => OrderDual.toDual (fR b)) h).strictAnti_of_injective
      ((hreg.comp (Fin.natAdd_injective q p)).comp sR.injective)
  refine ⟨(sL.symm, sR.symm), ⟨fun i j hij hjp => ?_, fun i j hpi hij => ?_⟩, ?_⟩
  · have hip : i.val < p := Nat.lt_trans hij hjp
    rw [show i = Fin.castAdd q ⟨i.val, hip⟩ from rfl,
      show j = Fin.castAdd q ⟨j.val, hjp⟩ from rfl, actCompact_left, actCompact_left]
    exact haL (show (⟨i.val, hip⟩ : Fin p) < ⟨j.val, hjp⟩ from hij)
  · rw [fin_eq_natAdd i hpi, fin_eq_natAdd j (le_trans hpi hij.le), actCompact_right,
      actCompact_right]
    exact haR (show i.val - p < j.val - p by omega)
  · rintro ⟨u, v⟩ hdom
    have hu_anti : StrictAnti (fun a : Fin p => (fL ∘ sL) ((u * sL).symm a)) := fun a b hab => by
      simpa [fL, Equiv.Perm.mul_def] using hdom.1 (Fin.castAdd q a) (Fin.castAdd q b) hab b.isLt
    have hv_anti : StrictAnti (fun b : Fin q => (fR ∘ sR) ((v * sR).symm b)) := fun a b hab => by
      simpa [fR, Equiv.Perm.mul_def] using hdom.2 (Fin.natAdd p a) (Fin.natAdd p b)
        (by simp) (by simp [hab])
    exact Prod.ext (eq_inv_of_mul_eq_one_left (perm_eq_one_of_strictAnti haL hu_anti))
      (eq_inv_of_mul_eq_one_left (perm_eq_one_of_strictAnti haR hv_anti))

/-- Finset of `p`-element index subsets of `Fin (p + q)`. -/
def pSubsets (p q : ℕ) : Finset (Finset (Fin (p + q))) := Finset.powersetCard p Finset.univ

/-- Cardinality `(pSubsets p q).card = choose (p + q) p`. -/
@[scoped simp] theorem card_pSubsets (p q : ℕ) : (pSubsets p q).card = choose (p + q) p := by
  rw [pSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Complement cardinality `Sᶜ.card = q` for every `S ∈ pSubsets p q`. -/
theorem compl_pSubsets {p q : ℕ} {S : Finset (Fin (p + q))} (hS : S ∈ pSubsets p q) :
    Sᶜ.card = q := by
  rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2,
    Nat.add_sub_cancel_left]

/-- Canonical `(p, q)`-shuffle permutation attached to `S ∈ pSubsets p q`. -/
noncomputable def shufOfSub (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S ∈ pSubsets p q) :
    Equiv.Perm (Fin (p + q)) :=
  let hc : S.card = p := (Finset.mem_powersetCard.mp hS).2
  let hcc : Sᶜ.card = q := compl_pSubsets hS
  let f : Fin p ⊕ Fin q → Fin (p + q) := Sum.elim (S.orderEmbOfFin hc) (Sᶜ.orderEmbOfFin hcc)
  have hfinj : Function.Injective f := fun x y hxy => by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl ((S.orderEmbOfFin hc).injective hxy)
      | inr b =>
        have heq : S.orderEmbOfFin hc a = Sᶜ.orderEmbOfFin hcc b := hxy
        exact absurd (heq ▸ Finset.orderEmbOfFin_mem S hc a)
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hcc b))
    | inr a =>
      cases y with
      | inl b =>
        have heq : Sᶜ.orderEmbOfFin hcc a = S.orderEmbOfFin hc b := hxy
        exact absurd (Finset.orderEmbOfFin_mem S hc b)
          (Finset.mem_compl.mp (heq ▸ Finset.orderEmbOfFin_mem Sᶜ hcc a))
      | inr b => exact congrArg Sum.inr ((Sᶜ.orderEmbOfFin hcc).injective hxy)
  (Equiv.ofBijective (f ∘ finSumFinEquiv.symm)
    ((Finite.injective_iff_bijective).mp (hfinj.comp finSumFinEquiv.symm.injective))).symm

/-- Inverse evaluation of `shufOfSub` on the `U(p)` block. -/
@[scoped simp] theorem shuf_left (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S ∈ pSubsets p q)
    (a : Fin p) : (shufOfSub p q S hS).symm (Fin.castAdd q a) =
      S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2 a := by simp [shufOfSub]

/-- Inverse evaluation of `shufOfSub` on the `U(q)` block. -/
@[scoped simp] theorem shuf_right (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S ∈ pSubsets p q)
    (b : Fin q) : (shufOfSub p q S hS).symm (Fin.natAdd p b) =
      Sᶜ.orderEmbOfFin (compl_pSubsets hS) b := by simp [shufOfSub]

/-- Finset of all `W_K`-dominant parameters inside the `W_G`-orbit of `base`. -/
def orbitChambers (p q : ℕ) (base : Fin (p + q) → ℤ) : Finset (Fin (p + q) → ℤ) :=
  (Finset.univ.image (fun w : Equiv.Perm (Fin (p + q)) => actPermParam w base)).filter
    (IsCompactDominant p q)

/-- Membership characterization for `orbitChambers p q base`. -/
@[scoped simp] theorem mem_orbitChambers (p q : ℕ) (base lam2 : Fin (p + q) → ℤ) :
    lam2 ∈ orbitChambers p q base ↔
      (∃ w : Equiv.Perm (Fin (p + q)), actPermParam w base = lam2) ∧
        IsCompactDominant p q lam2 := by simp [orbitChambers]

/-- **Chamber Counting Theorem**: for any strictly decreasing `base`, `orbitChambers p q base`
has cardinality `choose (p + q) p` via `shufOfSub`. -/
theorem card_orbitChambers (p q : ℕ) {base : Fin (p + q) → ℤ} (hbase : StrictAnti base) :
    (orbitChambers p q base).card = choose (p + q) p := by
  rw [← card_pSubsets p q]
  symm
  refine Finset.card_bij (fun S hS => actPermParam (shufOfSub p q S hS) base)
    (fun S hS => ?_) (fun S₁ hS₁ S₂ hS₂ heq => ?_) (fun lam2 hlam => ?_)
  · rw [mem_orbitChambers]
    refine ⟨⟨shufOfSub p q S hS, rfl⟩, fun i j hij hjp => ?_, fun i j hpi hij => ?_⟩
    · have hip : i.val < p := Nat.lt_trans hij hjp
      rw [show i = Fin.castAdd q ⟨i.val, hip⟩ from rfl,
        show j = Fin.castAdd q ⟨j.val, hjp⟩ from rfl]
      dsimp only [actPermParam]
      rw [shuf_left, shuf_left]
      exact hbase ((S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2).strictMono hij)
    · rw [fin_eq_natAdd i hpi, fin_eq_natAdd j (le_trans hpi hij.le)]
      dsimp only [actPermParam]
      rw [shuf_right, shuf_right]
      exact hbase ((Sᶜ.orderEmbOfFin (compl_pSubsets hS)).strictMono
        (show i.val - p < j.val - p by omega))
  · have hc₁ : S₁.card = p := (Finset.mem_powersetCard.mp hS₁).2
    have hc₂ : S₂.card = p := (Finset.mem_powersetCard.mp hS₂).2
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hc₁, hc₂])
    obtain ⟨a, rfl⟩ : x ∈ Set.range (S₁.orderEmbOfFin hc₁) :=
      (Finset.range_orderEmbOfFin S₁ hc₁).symm ▸ hx
    have ha := congrFun heq (Fin.castAdd q a)
    simp only [actPermParam, shuf_left] at ha
    rw [hbase.injective ha]
    exact Finset.orderEmbOfFin_mem S₂ hc₂ a
  · obtain ⟨⟨w, rfl⟩, hdom⟩ := (mem_orbitChambers p q base lam2).mp hlam
    let embL : Fin p ↪ Fin (p + q) :=
      ⟨fun a => w.symm (Fin.castAdd q a), w.symm.injective.comp (Fin.castAdd_injective p q)⟩
    let S : Finset (Fin (p + q)) := Finset.univ.map embL
    have hScard : S.card = p := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hSmem : S ∈ pSubsets p q := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    refine ⟨S, hSmem, ?_⟩
    let oEmbL : Fin p ↪o Fin (p + q) := OrderEmbedding.ofStrictMono embL
      (strictMono_of_anti_comp hbase embL
        (fun a b hab => hdom.1 (Fin.castAdd q a) (Fin.castAdd q b) hab b.isLt))
    have hrangeL : Set.range oEmbL = (S : Set (Fin (p + q))) := by
      ext x
      simp [S, oEmbL]
    have heqL : oEmbL = S.orderEmbOfFin hScard :=
      OrderEmbedding.eq_of_range_eq (hrangeL.trans (Finset.range_orderEmbOfFin S hScard).symm)
    let embR : Fin q ↪ Fin (p + q) :=
      ⟨fun b => w.symm (Fin.natAdd p b), w.symm.injective.comp (Fin.natAdd_injective q p)⟩
    let oEmbR : Fin q ↪o Fin (p + q) := OrderEmbedding.ofStrictMono embR
      (strictMono_of_anti_comp hbase embR
        (fun a b hab => hdom.2 (Fin.natAdd p a) (Fin.natAdd p b) (by simp) (by simp [hab])))
    have hSc_card : Sᶜ.card = q := compl_pSubsets hSmem
    have hsubR : Finset.univ.map embR = Sᶜ := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_compl.mpr fun hxS => ?_) ?_
      · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨a, _, hab_eq⟩ := Finset.mem_map.mp hxS
        have hval := congrArg Fin.val (w.symm.injective hab_eq)
        simp at hval
        have ha := a.isLt
        omega
      · rw [hSc_card, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hrangeR : Set.range oEmbR = (↑(Sᶜ) : Set (Fin (p + q))) := by
      rw [← hsubR]
      ext x
      simp [oEmbR]
    have heqR : oEmbR = Sᶜ.orderEmbOfFin hSc_card :=
      OrderEmbedding.eq_of_range_eq (hrangeR.trans (Finset.range_orderEmbOfFin Sᶜ hSc_card).symm)
    ext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a =>
      have hvalL : S.orderEmbOfFin hScard a = w.symm (Fin.castAdd q a) :=
        (congrFun (congrArg DFunLike.coe heqL) a).symm
      simp only [finSumFinEquiv_apply_left, actPermParam, shuf_left, hvalL]
    | inr b =>
      have hvalR : Sᶜ.orderEmbOfFin hSc_card b = w.symm (Fin.natAdd p b) :=
        (congrFun (congrArg DFunLike.coe heqR) b).symm
      simp only [finSumFinEquiv_apply_right, actPermParam, shuf_right, hvalR]

/-! ### 3. Regular Torus, Vandermonde Denominator, and Alternating Character Formulas -/

/-- Regularity predicate on the algebraic torus `(ℂˣ)^(p + q)`. -/
def IsRegularTorus (p q : ℕ) (z : Fin (p + q) → ℂ) : Prop :=
  (∀ i : Fin (p + q), z i ≠ 0) ∧ Function.Injective z

/-- Regularity predicate on the unit torus `U(1)^(p + q)` (unit-norm injective tuples in `ℂ`). -/
def IsUnitTorus (p q : ℕ) (z : Fin (p + q) → ℂ) : Prop :=
  (∀ i : Fin (p + q), ‖z i‖ = 1) ∧ Function.Injective z

/-- Every unit-circle regular torus point lies in `IsRegularTorus`. -/
theorem reg_of_unit (p q : ℕ) {z : Fin (p + q) → ℂ} (hz : IsUnitTorus p q z) :
    IsRegularTorus p q z :=
  ⟨fun i => norm_ne_zero_iff.mp ((hz.1 i).symm ▸ one_ne_zero), hz.2⟩

/-- Polynomial Vandermonde Weyl denominator `Δ_G(z) = ∏_{i < j} (z_i - z_j)` on `T`. -/
def weylDenom (p q : ℕ) (z : Fin (p + q) → ℂ) : ℂ :=
  ∏ i : Fin (p + q), ∏ j ∈ Finset.Ioi i, (z i - z j)

/-- Exact characterization: `weylDenom p q z ≠ 0` iff `z` is injective. -/
theorem weylDenom_iff (p q : ℕ) (z : Fin (p + q) → ℂ) :
    weylDenom p q z ≠ 0 ↔ Function.Injective z := by
  rw [weylDenom]
  simp_rw [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, Finset.mem_Ioi, sub_ne_zero]
  refine ⟨fun h i j hij => ?_, fun hinj i j hij heq => hij.ne (hinj heq)⟩
  by_contra hne
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact h i j hlt hij
  · exact hne rfl
  · exact h j i hgt hij.symm

/-- **Mandatory Regularity Guard**: `weylDenom p q z ≠ 0` under `IsRegularTorus p q z`. -/
theorem weylDenom_nonzero (p q : ℕ) {z : Fin (p + q) → ℂ} (hz : IsRegularTorus p q z) :
    weylDenom p q z ≠ 0 := (weylDenom_iff p q z).mpr hz.2

/-- Left action of `Perm (Fin n)` on torus coordinates `(w · z)_i = z(w⁻¹ i)` via `.symm`. -/
def actPermTorus {n : ℕ} (w : Equiv.Perm (Fin n)) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => z (w.symm i)

/-- Compact Weyl action on torus coordinates. -/
def actCompactTorus (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (z : Fin (p + q) → ℂ) : Fin (p + q) → ℂ :=
  actPermTorus (embedCompactWeyl p q u v) z

/-- **Weyl Denominator Skew-Symmetry** under `w ∈ Perm (Fin (p + q))`. -/
theorem weylDenom_perm (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (z : Fin (p + q) → ℂ) :
    weylDenom p q (actPermTorus w z) = ((Equiv.Perm.sign w : ℤˣ) : ℂ) * weylDenom p q z := by
  have hvand : ∀ y : Fin (p + q) → ℂ, weylDenom p q y = (Matrix.vandermonde (-y)).det := fun y => by
    rw [Matrix.det_vandermonde, weylDenom]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp [sub_eq_add_neg, add_comm]
  rw [hvand (actPermTorus w z), hvand z]
  have hsub : Matrix.vandermonde (-actPermTorus w z) =
      (Matrix.vandermonde (-z)).submatrix w.symm id := by
    ext i j
    simp [Matrix.vandermonde, actPermTorus]
  have hsign : Equiv.Perm.sign w.symm = Equiv.Perm.sign w := Equiv.Perm.sign_inv w
  rw [hsub, Matrix.det_permute, hsign]

/-- Exact unitary Harish-Chandra sign `(-1)^(p * q)` on `U(p, q)`. -/
def hcUnitarySign (p q : ℕ) : ℂ := (-1 : ℂ) ^ (p * q)

/-- `hcUnitarySign p q` squares to `1`. -/
@[scoped simp] theorem unitarySign_sq (p q : ℕ) : hcUnitarySign p q * hcUnitarySign p q = 1 := by
  rw [hcUnitarySign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Unit norm of `hcUnitarySign p q`. -/
@[scoped simp] theorem norm_unitarySign (p q : ℕ) : ‖hcUnitarySign p q‖ = 1 := by
  simp [hcUnitarySign]

private theorem unitarySign_ne_zero (p q : ℕ) : hcUnitarySign p q ≠ 0 :=
  pow_ne_zero (p * q) (by norm_num)

/-- Shifted integer exponent `(lam2_i + (p + q - 1)) / 2` matching `weylDenom`. -/
def hcExp (p q : ℕ) (lam2 : Fin (p + q) → ℤ) (i : Fin (p + q)) : ℤ :=
  (lam2 i + ((p + q : ℤ) - 1)) / 2

/-- Under `IsHCParity`, `2 * hcExp p q lam2 i = lam2 i + (p + q - 1)` exactly. -/
theorem double_hcExp (p q : ℕ) {lam2 : Fin (p + q) → ℤ} (hp : IsHCParity p q lam2)
    (i : Fin (p + q)) : 2 * hcExp p q lam2 i = lam2 i + ((p + q : ℤ) - 1) := by
  obtain ⟨k, hk⟩ := (parity_iff_even p q lam2).mp hp i
  rw [hcExp, hk]
  omega

/-- Laurent torus monomial `∏ i, z_i ^ (m_i)` on `Fin n → ℂ`. -/
noncomputable def torusMonom {n : ℕ} (m : Fin n → ℤ) (z : Fin n → ℂ) : ℂ := ∏ i : Fin n, z i ^ (m i)

/-- Unit modulus of `torusMonom m z` on `U(1)^n`. -/
theorem norm_torusMonom {n : ℕ} (m : Fin n → ℤ) {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖z i‖ = 1) :
    ‖torusMonom m z‖ = 1 := by
  rw [torusMonom, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [norm_zpow, hz i, one_zpow]

private theorem cUnit_props (u : ℤˣ) :
    ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 ∧ ‖((u : ℤ) : ℂ)‖ = 1 ∧ ((u : ℤ) : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or u with h | h
  · simp [h]
  · simp [h]

/-- Harish-Chandra's `W_K`-alternating numerator over `Perm (Fin p) × Perm (Fin q)`. -/
noncomputable def hcNumerator (p q : ℕ) (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) : ℂ :=
  ∑ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
    ((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℂ) *
      torusMonom (hcExp p q (actCompactParam p q w.1 w.2 lam2)) z

/-- Uniform `|W_K| = p! q!` norm bound on `hcNumerator` over `U(1)^(p + q)`. -/
theorem norm_hcNumerator (p q : ℕ) (lam2 : Fin (p + q) → ℤ) {z : Fin (p + q) → ℂ}
    (hz : ∀ i : Fin (p + q), ‖z i‖ = 1) :
    ‖hcNumerator p q lam2 z‖ ≤ (p.factorial * q.factorial : ℝ) := by
  rw [hcNumerator]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      ‖((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℂ) *
        torusMonom (hcExp p q (actCompactParam p q w.1 w.2 lam2)) z‖ = 1 := fun w => by
    rw [norm_mul, (cUnit_props _).2.1, one_mul, norm_torusMonom _ hz]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_compactProd, nsmul_eq_mul, mul_one,
    Nat.cast_mul]
  exact le_rfl

/-- Signed ratio `(-1)^(pq) * hcNumerator / weylDenom` on `ℂ^(p + q)`, returning `0` when
`weylDenom = 0`. -/
noncomputable def hcRegChar (p q : ℕ) (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) : ℂ :=
  let d := weylDenom p q z
  if d ≠ 0 then hcUnitarySign p q * hcNumerator p q lam2 z / d else 0

private theorem hcRegChar_of_zero {p q : ℕ} (lam2 : Fin (p + q) → ℤ) {z : Fin (p + q) → ℂ}
    (hd : weylDenom p q z = 0) : hcRegChar p q lam2 z = 0 := by
  dsimp only [hcRegChar]
  simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]

private theorem hcRegChar_of_ne {p q : ℕ} (lam2 : Fin (p + q) → ℤ) {z : Fin (p + q) → ℂ}
    (hd : weylDenom p q z ≠ 0) :
    hcRegChar p q lam2 z = hcUnitarySign p q * hcNumerator p q lam2 z / weylDenom p q z := by
  dsimp only [hcRegChar]
  simp only [hd, ne_eq, not_false_eq_true, ↓reduceIte]

/-- Product identity `weylDenom * hcRegChar = (-1)^(pq) * hcNumerator` on `IsRegularTorus`. -/
theorem denom_mul_char (p q : ℕ) (lam2 : Fin (p + q) → ℤ) {z : Fin (p + q) → ℂ}
    (hz : IsRegularTorus p q z) :
    weylDenom p q z * hcRegChar p q lam2 z = hcUnitarySign p q * hcNumerator p q lam2 z := by
  have hd : weylDenom p q z ≠ 0 := weylDenom_nonzero p q hz
  rw [hcRegChar_of_ne lam2 hd]
  exact mul_div_cancel₀ _ hd

/-- Chamber orientation sign `ε(λ) ∈ {±1}` sorting `lam2` into decreasing order. -/
def chamberSign (p q : ℕ) (lam2 : Fin (p + q) → ℤ) : ℂ :=
  ((Equiv.Perm.sign (Tuple.sort (fun i : Fin (p + q) => OrderDual.toDual (lam2 i))) : ℤˣ) : ℂ)

/-- `chamberSign p q lam2` squares to `1`. -/
@[scoped simp] theorem chamberSign_sq (p q : ℕ) (lam2 : Fin (p + q) → ℤ) :
    chamberSign p q lam2 * chamberSign p q lam2 = 1 := (cUnit_props _).1

/-- Skew-symmetry of `chamberSign` under `Perm (Fin (p + q))` on regular parameters. -/
theorem chamberSign_perm (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) {lam2 : Fin (p + q) → ℤ}
    (hreg : IsRegularHC p q lam2) :
    chamberSign p q (actPermParam w lam2) =
      ((Equiv.Perm.sign w : ℤˣ) : ℂ) * chamberSign p q lam2 := by
  let s₀ := Tuple.sort (fun i : Fin (p + q) => OrderDual.toDual (lam2 i))
  let s₁ := Tuple.sort (fun i : Fin (p + q) => OrderDual.toDual (actPermParam w lam2 i))
  have ha₀ : StrictAnti (lam2 ∘ s₀) :=
    (show Antitone (lam2 ∘ s₀) from fun _ _ h =>
      Tuple.monotone_sort (fun i => OrderDual.toDual (lam2 i)) h).strictAnti_of_injective
      (hreg.comp s₀.injective)
  have ha₁ : StrictAnti (actPermParam w lam2 ∘ s₁) :=
    (show Antitone (actPermParam w lam2 ∘ s₁) from fun _ _ h =>
      Tuple.monotone_sort (fun i =>
        OrderDual.toDual (actPermParam w lam2 i)) h).strictAnti_of_injective
      ((hreg.comp w.symm.injective).comp s₁.injective)
  have h1 : s₁.symm * w * s₀ = 1 := perm_eq_one_of_strictAnti ha₀ fun a b hab => by
    simpa [actPermParam, Equiv.Perm.mul_def] using ha₁ hab
  have hs₁ : w * s₀ = s₁ := Equiv.ext fun i => by
    simpa [Equiv.Perm.mul_apply] using congrArg (fun g => s₁ (g i)) h1
  change ((Equiv.Perm.sign s₁ : ℤˣ) : ℂ) =
      ((Equiv.Perm.sign w : ℤˣ) : ℂ) * ((Equiv.Perm.sign s₀ : ℤˣ) : ℂ)
  rw [← hs₁, map_mul, Units.val_mul, Int.cast_mul]

/-- Chamber-sign-adjusted torus character formula `chamberSign p q lam2 * hcRegChar p q lam2 z`. -/
noncomputable def hcTrueChar (p q : ℕ) (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) : ℂ :=
  chamberSign p q lam2 * hcRegChar p q lam2 z

/-! ### 4. Symmetry, Orthogonality, Injectivity on `(ℂˣ)^(p + q)`, and Multiset Orbits -/

/-- `W_K`-skew-symmetry of `hcNumerator` under compact Weyl action on torus coordinates. -/
theorem hcNumerator_torus (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) :
    hcNumerator p q lam2 (actCompactTorus p q u v z) =
      ((Equiv.Perm.sign u * Equiv.Perm.sign v : ℤˣ) : ℂ) * hcNumerator p q lam2 z := by
  rw [hcNumerator, hcNumerator, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft (u, v)) _ _ fun w => ?_).symm
  let m := hcExp p q (actCompactParam p q w.1 w.2 lam2)
  have hact : hcExp p q (actCompactParam p q (u * w.1) (v * w.2) lam2) =
      actPermParam (embedCompactWeyl p q u v) m := by
    rw [actCompactParam, embedCompact_mul, actPerm_mul]
    rfl
  have hmon : torusMonom (hcExp p q (actCompactParam p q (u * w.1) (v * w.2) lam2))
      (actCompactTorus p q u v z) = torusMonom m z := by
    rw [hact, actCompactTorus, torusMonom, torusMonom]
    exact Equiv.prod_comp (embedCompactWeyl p q u v).symm (fun k => z k ^ m k)
  change _ = ((Equiv.Perm.sign (u * w.1) * Equiv.Perm.sign (v * w.2) : ℤˣ) : ℂ) *
      torusMonom (hcExp p q (actCompactParam p q (u * w.1) (v * w.2) lam2))
        (actCompactTorus p q u v z)
  rw [hmon, map_mul, map_mul]
  push_cast
  ring

/-- **Compact-Weyl Torus Invariance**: `hcRegChar` is invariant under `W_K`-conjugation on `T`. -/
theorem regChar_torus (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) :
    hcRegChar p q lam2 (actCompactTorus p q u v z) = hcRegChar p q lam2 z := by
  let s : ℂ := ((Equiv.Perm.sign u * Equiv.Perm.sign v : ℤˣ) : ℂ)
  have hs0 : s ≠ 0 := (cUnit_props _).2.2
  have hden : weylDenom p q (actCompactTorus p q u v z) = s * weylDenom p q z := by
    rw [actCompactTorus, weylDenom_perm, sign_embedCompact]
  by_cases hd : weylDenom p q z = 0
  · rw [hcRegChar_of_zero lam2 (by rw [hden, hd, mul_zero]), hcRegChar_of_zero lam2 hd]
  · have hden' : weylDenom p q (actCompactTorus p q u v z) ≠ 0 := hden ▸ mul_ne_zero hs0 hd
    rw [hcRegChar_of_ne lam2 hden', hcRegChar_of_ne lam2 hd, hden, hcNumerator_torus]
    change hcUnitarySign p q * (s * hcNumerator p q lam2 z) / (s * weylDenom p q z) = _
    rw [show hcUnitarySign p q * (s * hcNumerator p q lam2 z) =
        s * (hcUnitarySign p q * hcNumerator p q lam2 z) by ring, mul_div_mul_left _ _ hs0]

/-- Compact-Weyl torus invariance of `hcTrueChar`. -/
theorem trueChar_torus (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) :
    hcTrueChar p q lam2 (actCompactTorus p q u v z) = hcTrueChar p q lam2 z := by
  rw [hcTrueChar, hcTrueChar, regChar_torus]

/-- Parameter `W_K`-skew-symmetry of `hcNumerator`. -/
theorem hcNumerator_param (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) :
    hcNumerator p q (actCompactParam p q u v lam2) z =
      ((Equiv.Perm.sign u * Equiv.Perm.sign v : ℤˣ) : ℂ) * hcNumerator p q lam2 z := by
  rw [hcNumerator, hcNumerator, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight (u.symm, v.symm)) _ _ fun w => ?_).symm
  have hu_inv : w.1 * u.symm * u = w.1 :=
    Equiv.ext fun a => congrArg w.1 (Equiv.symm_apply_apply u a)
  have hv_inv : w.2 * v.symm * v = w.2 :=
    Equiv.ext fun b => congrArg w.2 (Equiv.symm_apply_apply v b)
  have hact : actCompactParam p q (w.1 * u.symm) (w.2 * v.symm)
      (actCompactParam p q u v lam2) = actCompactParam p q w.1 w.2 lam2 := by
    rw [actCompactParam, actCompactParam, ← actPerm_mul, ← embedCompact_mul, hu_inv, hv_inv,
      actCompactParam]
  change _ = ((Equiv.Perm.sign (w.1 * u.symm) * Equiv.Perm.sign (w.2 * v.symm) : ℤˣ) : ℂ) *
      torusMonom (hcExp p q (actCompactParam p q (w.1 * u.symm) (w.2 * v.symm)
        (actCompactParam p q u v lam2))) z
  have hsu : Equiv.Perm.sign u.symm = Equiv.Perm.sign u := Equiv.Perm.sign_inv u
  have hsv : Equiv.Perm.sign v.symm = Equiv.Perm.sign v := Equiv.Perm.sign_inv v
  rw [hact, map_mul, map_mul, hsu, hsv]
  push_cast
  ring

/-- Parameter `W_K`-skew-symmetry of `hcRegChar`. -/
theorem regChar_param (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ) :
    hcRegChar p q (actCompactParam p q u v lam2) z =
      ((Equiv.Perm.sign u * Equiv.Perm.sign v : ℤˣ) : ℂ) * hcRegChar p q lam2 z := by
  by_cases hd : weylDenom p q z = 0
  · rw [hcRegChar_of_zero _ hd, hcRegChar_of_zero _ hd, mul_zero]
  · rw [hcRegChar_of_ne _ hd, hcRegChar_of_ne _ hd, hcNumerator_param]
    ring

/-- **Parameter `W_K`-Invariance of `hcTrueChar`** on regular parameters. -/
theorem trueChar_param (p q : ℕ) (u : Equiv.Perm (Fin p)) (v : Equiv.Perm (Fin q))
    {lam2 : Fin (p + q) → ℤ} (hreg : IsRegularHC p q lam2) (z : Fin (p + q) → ℂ) :
    hcTrueChar p q (actCompactParam p q u v lam2) z = hcTrueChar p q lam2 z := by
  rw [hcTrueChar, hcTrueChar, actCompactParam, chamberSign_perm p q _ hreg, sign_embedCompact,
    ← actCompactParam, regChar_param]
  let s : ℂ := ((Equiv.Perm.sign u * Equiv.Perm.sign v : ℤˣ) : ℂ)
  have hsq : s * s = 1 := (cUnit_props _).1
  calc
    (s * chamberSign p q lam2) * (s * hcRegChar p q lam2 z) =
        (s * s) * (chamberSign p q lam2 * hcRegChar p q lam2 z) := by ring
    _ = chamberSign p q lam2 * hcRegChar p q lam2 z := by rw [hsq, one_mul]

/-- Uniform norm bound `‖weylDenom p q z * hcTrueChar p q lam2 z‖ ≤ p! q!` on `IsUnitTorus`. -/
theorem tempered_trueChar (p q : ℕ) (lam2 : Fin (p + q) → ℤ) {z : Fin (p + q) → ℂ}
    (hz : IsUnitTorus p q z) :
    ‖weylDenom p q z * hcTrueChar p q lam2 z‖ ≤ (p.factorial * q.factorial : ℝ) := by
  have hcs : ‖chamberSign p q lam2‖ = 1 := (cUnit_props _).2.1
  have hmul : weylDenom p q z * hcTrueChar p q lam2 z =
      chamberSign p q lam2 * (weylDenom p q z * hcRegChar p q lam2 z) := by
    rw [hcTrueChar]
    ring
  rw [hmul, norm_mul, hcs, one_mul, denom_mul_char p q lam2 (reg_of_unit p q hz), norm_mul,
    norm_unitarySign, one_mul]
  exact norm_hcNumerator p q lam2 hz.1

/-- Formal algebraic inner product of the `W_K`-alternating exponent sums `hcNumerator` for
`lam2` and `mu2`, computed by matching shifted exponent tuples `hcExp`. -/
noncomputable def altCharInner (p q : ℕ) (lam2 mu2 : Fin (p + q) → ℤ) : ℂ :=
  ∑ w₁ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
    ∑ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      if hcExp p q (actCompactParam p q w₁.1 w₁.2 lam2) =
          hcExp p q (actCompactParam p q w₂.1 w₂.2 mu2) then
        ((Equiv.Perm.sign w₁.1 * Equiv.Perm.sign w₁.2 *
          (Equiv.Perm.sign w₂.1 * Equiv.Perm.sign w₂.2) : ℤˣ) : ℂ)
      else 0

/-- Symmetry of `altCharInner`. -/
theorem altInner_symm (p q : ℕ) (lam2 mu2 : Fin (p + q) → ℤ) :
    altCharInner p q lam2 mu2 = altCharInner p q mu2 lam2 := by
  rw [altCharInner, altCharInner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_
  rcases eq_or_ne (hcExp p q (actCompactParam p q w₁.1 w₁.2 lam2))
      (hcExp p q (actCompactParam p q w₂.1 w₂.2 mu2)) with h | h
  · rw [h]
    simp only [↓reduceIte]
    rw [mul_comm (Equiv.Perm.sign w₁.1 * Equiv.Perm.sign w₁.2)]
  · have h' : hcExp p q (actCompactParam p q w₂.1 w₂.2 mu2) ≠
        hcExp p q (actCompactParam p q w₁.1 w₁.2 lam2) := fun heq => h heq.symm
    simp only [h, h', ↓reduceIte]

private theorem hcExp_inj_of_parity {p q : ℕ} {a b : Fin (p + q) → ℤ}
    (ha : IsHCParity p q a) (hb : IsHCParity p q b) (heq : hcExp p q a = hcExp p q b) : a = b :=
  funext fun i => by
    have h1 := double_hcExp p q ha i
    have h2 := double_hcExp p q hb i
    have hi := congrFun heq i
    linarith

private theorem parity_actPerm {p q : ℕ} (w : Equiv.Perm (Fin (p + q))) {lam2 : Fin (p + q) → ℤ}
    (hp : IsHCParity p q lam2) : IsHCParity p q (actPermParam w lam2) := fun i => hp (w.symm i)

private theorem compact_exp_inj {p q : ℕ} {lam2 : Fin (p + q) → ℤ}
    (hp : IsHCParity p q lam2) (hreg : IsRegularHC p q lam2) :
    Function.Injective (fun w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) =>
      hcExp p q (actCompactParam p q w.1 w.2 lam2)) := by
  intro w₁ w₂ hexp
  have hlam_eq := hcExp_inj_of_parity (parity_actPerm _ hp) (parity_actPerm _ hp) hexp
  refine compactHom_inj p q (Equiv.ext fun i => ?_)
  have hi := congrFun hlam_eq (embedCompactWeyl p q w₁.1 w₁.2 i)
  change lam2 ((embedCompactWeyl p q w₁.1 w₁.2).symm (embedCompactWeyl p q w₁.1 w₁.2 i)) =
      lam2 ((embedCompactWeyl p q w₂.1 w₂.2).symm (embedCompactWeyl p q w₁.1 w₁.2 i)) at hi
  rw [Equiv.symm_apply_apply] at hi
  have hmul := congrArg (embedCompactWeyl p q w₂.1 w₂.2) (hreg hi)
  rw [Equiv.apply_symm_apply] at hmul
  exact hmul.symm

private theorem no_compact_match {p q : ℕ} {lam2 mu2 : Fin (p + q) → ℤ}
    (hlam : IsChamberParam p q lam2) (hmu : IsChamberParam p q mu2) (hne : lam2 ≠ mu2)
    (w₁ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    hcExp p q (actCompactParam p q w₁.1 w₁.2 lam2) ≠
      hcExp p q (actCompactParam p q w₂.1 w₂.2 mu2) := by
  intro hexp
  have hlam_eq := hcExp_inj_of_parity (parity_actPerm _ hlam.1) (parity_actPerm _ hmu.1) hexp
  have h1 : w₂.1.symm * w₂.1 = 1 := Equiv.ext fun a => Equiv.symm_apply_apply w₂.1 a
  have h2 : w₂.2.symm * w₂.2 = 1 := Equiv.ext fun b => Equiv.symm_apply_apply w₂.2 b
  have hact : actCompactParam p q (w₂.1.symm * w₁.1) (w₂.2.symm * w₁.2) lam2 = mu2 := by
    rw [actCompactParam, embedCompact_mul, actPerm_mul, ← actCompactParam, hlam_eq,
      actCompactParam, ← actPerm_mul, ← embedCompact_mul, h1, h2, embedCompact_one, actPerm_one]
  obtain ⟨w0, _, hw0_uniq⟩ := unique_compactSort p q hlam.2.1
  have hid : (1, 1) = w0 := hw0_uniq (1, 1) (by simpa [actCompactParam] using hlam.2.2)
  have hquot : (w₂.1.symm * w₁.1, w₂.2.symm * w₁.2) = w0 :=
    hw0_uniq (w₂.1.symm * w₁.1, w₂.2.symm * w₁.2) (by
      dsimp only
      rw [hact]
      exact hmu.2.2)
  have heq1 : (w₂.1.symm * w₁.1, w₂.2.symm * w₁.2) = (1, 1) := hquot.trans hid.symm
  have hu : w₂.1.symm * w₁.1 = 1 := congrArg Prod.fst heq1
  have hv : w₂.2.symm * w₁.2 = 1 := congrArg Prod.snd heq1
  rw [hu, hv, actCompactParam, embedCompact_one, actPerm_one] at hact
  exact hne hact

/-- **Self-Norm Identity**: `altCharInner p q lam2 lam2 = p! q!` for regular parameters. -/
theorem altInner_self (p q : ℕ) {lam2 : Fin (p + q) → ℤ} (hp : IsHCParity p q lam2)
    (hreg : IsRegularHC p q lam2) :
    altCharInner p q lam2 lam2 = (p.factorial * q.factorial : ℂ) := by
  rw [altCharInner]
  have hinner : ∀ w₁ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      (∑ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
        if hcExp p q (actCompactParam p q w₁.1 w₁.2 lam2) =
            hcExp p q (actCompactParam p q w₂.1 w₂.2 lam2) then
          ((Equiv.Perm.sign w₁.1 * Equiv.Perm.sign w₁.2 *
            (Equiv.Perm.sign w₂.1 * Equiv.Perm.sign w₂.2) : ℤˣ) : ℂ)
        else 0) = 1 := fun w₁ => by
    rw [Finset.sum_eq_single w₁]
    · split_ifs with h
      · simp
      · exact False.elim (h rfl)
    · intro w₂ _ hw₂
      split_ifs with hexp
      · exact False.elim (hw₂ (compact_exp_inj hp hreg hexp).symm)
      · rfl
    · exact fun hmem => False.elim (hmem (Finset.mem_univ w₁))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_compactProd, nsmul_eq_mul, mul_one,
    Nat.cast_mul]

/-- Orthogonality of distinct `IsChamberParam` parameters under `altCharInner`. -/
theorem altInner_orthog (p q : ℕ) {lam2 mu2 : Fin (p + q) → ℤ}
    (hlam : IsChamberParam p q lam2) (hmu : IsChamberParam p q mu2) (hne : lam2 ≠ mu2) :
    altCharInner p q lam2 mu2 = 0 := by
  rw [altCharInner]
  refine Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => ?_
  split_ifs with hexp
  · exact False.elim (no_compact_match hlam hmu hne w₁ w₂ hexp)
  · rfl

private def encBase (B : ℕ) {n : ℕ} (m : Fin n → ℤ) : ℤ := ∑ i : Fin n, m i * (B : ℤ) ^ i.val

private theorem encBase_inj {B : ℕ} (hB : 2 ≤ B) {n : ℕ} {a b : Fin n → ℤ}
    (hbnd : ∀ i : Fin n, |a i - b i| < (B : ℤ)) (heq : encBase B a = encBase B b) : a = b := by
  induction n with
  | zero => exact funext fun i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ m ih =>
    have hdiff : ∑ i : Fin (m + 1), (a i - b i) * (B : ℤ) ^ i.val = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    rw [Fin.sum_univ_succ] at hdiff
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hdiff
    let S := ∑ x : Fin m, (a x.succ - b x.succ) * (B : ℤ) ^ x.val
    have hpull : ∑ x : Fin m, (a x.succ - b x.succ) * ((B : ℤ) * (B : ℤ) ^ x.val) =
        (B : ℤ) * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hpull] at hdiff
    have hdvd : (B : ℤ) ∣ |a 0 - b 0| := by
      rcases le_or_gt 0 (a 0 - b 0) with hge | hlt
      · exact (abs_of_nonneg hge).symm ▸ ⟨-S, by linarith⟩
      · exact (abs_of_neg hlt).symm ▸ ⟨S, by linarith⟩
    have h0 : a 0 = b 0 := by
      by_contra hne
      exact not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) hdvd) (hbnd 0)
    have hBS : (B : ℤ) * S = 0 := by
      have ha0 : a 0 - b 0 = 0 := sub_eq_zero.mpr h0
      linarith
    have hS0 : S = 0 := (mul_eq_zero.mp hBS).resolve_left (by omega)
    have hsub : encBase B (fun x : Fin m => a x.succ) -
        encBase B (fun x : Fin m => b x.succ) = S := by
      simp only [encBase, S, ← Finset.sum_sub_distrib, sub_mul]
    have htail := ih (fun x => hbnd x.succ) (by linarith)
    exact funext fun i => Fin.cases h0 (fun j => congrFun htail j) i

private theorem prod_zpow_base {n : ℕ} {c : ℂ} (hc : c ≠ 0) (e : Fin n → ℤ) :
    (∏ i : Fin n, c ^ (e i)) = c ^ (∑ i : Fin n, e i) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, zpow_add₀ hc, ih (fun j => e j.succ)]

private theorem torusMonom_powCurve {n : ℕ} (B t : ℕ) (ht : 2 ≤ t) (m : Fin n → ℤ) :
    torusMonom m (fun i : Fin n => ((t : ℂ) ^ (B ^ i.val))) =
      (((t : ℝ) ^ encBase B m : ℝ) : ℂ) := by
  have htc : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : ∀ i : Fin n, ((t : ℂ) ^ (B ^ i.val)) ^ (m i) =
      (t : ℂ) ^ (m i * (B : ℤ) ^ i.val) := fun i => by
    rw [← zpow_natCast (t : ℂ) (B ^ i.val), ← zpow_mul, mul_comm, Nat.cast_pow]
  rw [torusMonom]
  simp_rw [hstep]
  rw [prod_zpow_base htc, ← encBase, show (t : ℂ) = ((t : ℝ) : ℂ) by simp, Complex.ofReal_zpow]

private theorem isReg_powCurve (p q B t : ℕ) (hB : 2 ≤ B) (ht : 2 ≤ t) :
    IsRegularTorus p q (fun i : Fin (p + q) => ((t : ℂ) ^ (B ^ i.val))) := by
  refine ⟨fun i => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)), fun i j hij => ?_⟩
  have hnat : t ^ (B ^ i.val) = t ^ (B ^ j.val) := Nat.cast_injective (R := ℂ) (by simpa using hij)
  exact Fin.ext (Nat.pow_right_injective hB (Nat.pow_right_injective ht hnat))

private theorem sum_zpow_sub_le {α : Type} [Fintype α] (s : Finset α)
    (sgn : α → ℝ) (hsgn : ∀ x, |sgn x| = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : 1 ≤ r)
    (e : α → ℤ) (E : ℤ) (hlt : ∀ x ∈ s, e x < E) :
    |∑ x ∈ s, sgn x * r ^ (e x - (E - 1))| ≤ (Fintype.card α : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle1 : ∀ x ∈ s, |sgn x * r ^ (e x - (E - 1))| ≤ 1 := fun x hx => by
    have hlt_x := hlt x hx
    rw [abs_mul, hsgn x, one_mul, abs_of_pos (zpow_pos hr0 _)]
    exact zpow_le_one_of_nonpos₀ hr1 (by omega)
  refine (Finset.sum_le_sum hle1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (Finset.card_le_univ s)

private theorem max_left_contradiction {α : Type} [Fintype α]
    (sgn : α → ℝ) (hsgn : ∀ x, |sgn x| = 1) {c : ℝ} (hc : |c| = 1)
    {e₁ e₂ : α → ℤ} (hinj₁ : Function.Injective e₁) (hdisj : ∀ x y, e₁ x ≠ e₂ y)
    {E : ℤ} (hE₁ : ∀ x, e₁ x ≤ E) (hE₂ : ∀ y, e₂ y ≤ E) {w₀ : α} (hw₀ : e₁ w₀ = E)
    {r : ℝ} (hr0 : 0 < r) (hr1 : 1 ≤ r) (hr_val : r = 2 * (Fintype.card α : ℝ) + 2)
    (hscale : ∑ x : α, sgn x * r ^ (e₁ x - (E - 1)) =
      c * ∑ y : α, sgn y * r ^ (e₂ y - (E - 1))) : False := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun x : α => sgn x * r ^ (e₁ x - (E - 1))) (Finset.mem_univ w₀)
  have hmain : |sgn w₀ * r ^ (e₁ w₀ - (E - 1))| = r := by
    rw [hw₀, show E - (E - 1) = (1 : ℤ) by omega, zpow_one, abs_mul, hsgn w₀, one_mul,
      abs_of_pos hr0]
  have hrest₁ := sum_zpow_sub_le (Finset.univ.erase w₀) sgn hsgn hr0 hr1 e₁ E fun x hx =>
    lt_of_le_of_ne (hE₁ x) fun he => (Finset.mem_erase.mp hx).1 (hinj₁ (he.trans hw₀.symm))
  have hrest₂ : |c * ∑ y : α, sgn y * r ^ (e₂ y - (E - 1))| ≤ (Fintype.card α : ℝ) := by
    rw [abs_mul, hc, one_mul]
    exact sum_zpow_sub_le Finset.univ sgn hsgn hr0 hr1 e₂ E fun y _ =>
      lt_of_le_of_ne (hE₂ y) fun he => hdisj w₀ y (hw₀.trans he.symm)
  have hub : r ≤ (Fintype.card α : ℝ) + (Fintype.card α : ℝ) := by
    rw [← hmain, show sgn w₀ * r ^ (e₁ w₀ - (E - 1)) =
      c * (∑ y : α, sgn y * r ^ (e₂ y - (E - 1))) -
        ∑ x ∈ Finset.univ.erase w₀, sgn x * r ^ (e₁ x - (E - 1)) by linarith]
    exact (abs_sub _ _).trans (add_le_add hrest₂ hrest₁)
  linarith

private theorem hcNumerator_ne_signed (p q : ℕ) {lam2 mu2 : Fin (p + q) → ℤ}
    (hlam : IsChamberParam p q lam2) (hmu : IsChamberParam p q mu2) (hne : lam2 ≠ mu2)
    (eps : ℤˣ) :
    ∃ z : Fin (p + q) → ℂ, IsRegularTorus p q z ∧
      hcNumerator p q lam2 z ≠ ((eps : ℤ) : ℂ) * hcNumerator p q mu2 z := by
  let fAbs : Fin (p + q) → ℕ := fun k => (hcExp p q lam2 k).natAbs + (hcExp p q mu2 k).natAbs
  let M : ℕ := ∑ k : Fin (p + q), fAbs k
  let B : ℕ := 2 * M + 2
  have hB : 2 ≤ B := by omega
  have hdiffB : ∀ x y : ℤ, |x| ≤ (M : ℤ) → |y| ≤ (M : ℤ) → |x - y| < (B : ℤ) := fun x y hx hy => by
    have htri := abs_sub x y
    have hBi : (B : ℤ) = 2 * (M : ℤ) + 2 := by
      push_cast [B]
      ring
    linarith
  let W := Equiv.Perm (Fin p) × Equiv.Perm (Fin q)
  let K : ℕ := Fintype.card W
  let t : ℕ := 2 * K + 2
  have ht : 2 ≤ t := by omega
  let z : Fin (p + q) → ℂ := fun i => ((t : ℂ) ^ (B ^ i.val))
  refine ⟨z, isReg_powCurve p q B t hB ht, fun heq => ?_⟩
  have hbnd : ∀ (nu2 : Fin (p + q) → ℤ), (∀ j, (hcExp p q nu2 j).natAbs ≤ fAbs j) →
      ∀ (w : W) (i : Fin (p + q)), |hcExp p q (actCompactParam p q w.1 w.2 nu2) i| ≤ (M : ℤ) :=
    fun nu2 hle w i => by
      let j := (embedCompactWeyl p q w.1 w.2).symm i
      have hj : (hcExp p q nu2 j).natAbs ≤ M := (hle j).trans
        (Finset.single_le_sum (f := fAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      exact (Int.abs_eq_natAbs (hcExp p q nu2 j)).trans_le (Int.ofNat_le.mpr hj)
  have hbL := hbnd lam2 (fun j => Nat.le_add_right _ _)
  have hbR := hbnd mu2 (fun j => Nat.le_add_left _ _)
  let eL : W → ℤ := fun w => encBase B (hcExp p q (actCompactParam p q w.1 w.2 lam2))
  let eR : W → ℤ := fun w => encBase B (hcExp p q (actCompactParam p q w.1 w.2 mu2))
  have hinjL : Function.Injective eL := fun w₁ w₂ he =>
    compact_exp_inj hlam.1 hlam.2.1 (encBase_inj hB (fun i => hdiffB _ _ (hbL w₁ i) (hbL w₂ i)) he)
  have hinjR : Function.Injective eR := fun w₁ w₂ he =>
    compact_exp_inj hmu.1 hmu.2.1 (encBase_inj hB (fun i => hdiffB _ _ (hbR w₁ i) (hbR w₂ i)) he)
  have hdisj : ∀ w₁ w₂ : W, eL w₁ ≠ eR w₂ := fun w₁ w₂ he =>
    no_compact_match hlam hmu hne w₁ w₂
      (encBase_inj hB (fun i => hdiffB _ _ (hbL w₁ i) (hbR w₂ i)) he)
  have hr0 : (0 : ℝ) < (t : ℝ) := by positivity
  have hr1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
  let sgnW : W → ℝ := fun w => (((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℤ) : ℝ)
  have hsgn : ∀ w : W, |sgnW w| = 1 := fun w => by
    change |(((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℤ) : ℝ)| = 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2) with hs | hs
    · norm_num [hs]
    · norm_num [hs]
  have hre_sum : ∀ g : W → ℂ, (∑ w : W, g w).re = ∑ w : W, (g w).re :=
    fun g => map_sum Complex.reAddGroupHom g Finset.univ
  have hre_eval : ∀ nu2 : Fin (p + q) → ℤ,
      (hcNumerator p q nu2 z).re =
        ∑ w : W, sgnW w * (t : ℝ) ^ encBase B (hcExp p q (actCompactParam p q w.1 w.2 nu2)) :=
    fun nu2 => by
      rw [hcNumerator, hre_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [torusMonom_powCurve B t ht, show ((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℂ) =
        (sgnW w : ℂ) by simp [sgnW], ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre : ∑ w : W, sgnW w * (t : ℝ) ^ (eL w) =
      ((eps : ℤ) : ℝ) * ∑ w : W, sgnW w * (t : ℝ) ^ (eR w) := by
    have hreC := congrArg Complex.re heq
    rw [hre_eval lam2, show ((eps : ℤ) : ℂ) = (((eps : ℤ) : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, hre_eval mu2] at hreC
    exact hreC
  let allExp : Finset ℤ := Finset.univ.image eL ∪ Finset.univ.image eR
  have hneExp : allExp.Nonempty := ⟨eL (1, 1), Finset.mem_union_left _
    (Finset.mem_image_of_mem eL (Finset.mem_univ (1, 1)))⟩
  let E := allExp.max' hneExp
  have hEL : ∀ w : W, eL w ≤ E := fun w => Finset.le_max' allExp (eL w)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem eL (Finset.mem_univ w)))
  have hER : ∀ w : W, eR w ≤ E := fun w => Finset.le_max' allExp (eR w)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem eR (Finset.mem_univ w)))
  have hscale := congrArg (fun x : ℝ => x * (t : ℝ) ^ (-(E - 1))) hre
  simp only [Finset.sum_mul, mul_assoc, ← zpow_add₀ hr0.ne', ← sub_eq_add_neg] at hscale
  have heps : ((eps : ℤ) : ℝ) * ((eps : ℤ) : ℝ) = 1 ∧ |((eps : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or eps with he | he
    · norm_num [he]
    · norm_num [he]
  have hr_val : (t : ℝ) = 2 * (K : ℝ) + 2 := by simp [t]
  rcases Finset.mem_union.mp (Finset.max'_mem allExp hneExp) with h | h
  · obtain ⟨w₀, _, hw₀⟩ := Finset.mem_image.mp h
    exact max_left_contradiction sgnW hsgn heps.2 hinjL hdisj hEL hER hw₀ hr0 hr1 hr_val hscale
  · obtain ⟨w₀, _, hw₀⟩ := Finset.mem_image.mp h
    have hm := congrArg (fun x : ℝ => ((eps : ℤ) : ℝ) * x) hscale.symm
    rw [← mul_assoc, heps.1, one_mul] at hm
    exact max_left_contradiction sgnW hsgn heps.2 hinjR
      (fun w₁ w₂ he => hdisj w₂ w₁ he.symm) hER hEL hw₀ hr0 hr1 hr_val hm

/-- Injectivity of `hcRegChar` on `IsChamberParam`: if two chamber parameters induce equal
`hcRegChar` functions on `IsRegularTorus p q` (injective points of `(ℂˣ)^(p + q)`), then
`lam2 = mu2`. -/
theorem unique_regChar (p q : ℕ) {lam2 mu2 : Fin (p + q) → ℤ}
    (hlam : IsChamberParam p q lam2) (hmu : IsChamberParam p q mu2)
    (heq : ∀ z : Fin (p + q) → ℂ, IsRegularTorus p q z →
      hcRegChar p q lam2 z = hcRegChar p q mu2 z) : lam2 = mu2 := by
  by_contra hne
  obtain ⟨z, hz, hneq⟩ := hcNumerator_ne_signed p q hlam hmu hne 1
  have h1 := denom_mul_char p q lam2 hz
  have h2 := denom_mul_char p q mu2 hz
  rw [heq z hz] at h1
  exact hneq (by simpa using mul_left_cancel₀ (unitarySign_ne_zero p q) (h1.symm.trans h2))

/-- Injectivity of `hcTrueChar` on `IsChamberParam`: equality of `hcTrueChar` on
`IsRegularTorus p q` (injective points of `(ℂˣ)^(p + q)`) implies `lam2 = mu2`. -/
theorem unique_trueChar (p q : ℕ) {lam2 mu2 : Fin (p + q) → ℤ}
    (hlam : IsChamberParam p q lam2) (hmu : IsChamberParam p q mu2)
    (heq : ∀ z : Fin (p + q) → ℂ, IsRegularTorus p q z →
      hcTrueChar p q lam2 z = hcTrueChar p q mu2 z) : lam2 = mu2 := by
  by_contra hne
  let sL := Tuple.sort (fun i : Fin (p + q) => OrderDual.toDual (lam2 i))
  let sR := Tuple.sort (fun i : Fin (p + q) => OrderDual.toDual (mu2 i))
  let eps : ℤˣ := Equiv.Perm.sign sL * Equiv.Perm.sign sR
  obtain ⟨z, hz, hneq⟩ := hcNumerator_ne_signed p q hlam hmu hne eps
  have hmulD := congrArg (fun c => chamberSign p q lam2 * (weylDenom p q z * c)) (heq z hz)
  have hstep : ∀ nu2 : Fin (p + q) → ℤ,
      chamberSign p q lam2 * (weylDenom p q z * hcTrueChar p q nu2 z) = hcUnitarySign p q *
        ((chamberSign p q lam2 * chamberSign p q nu2) * hcNumerator p q nu2 z) :=
    fun nu2 => by
      rw [hcTrueChar, show chamberSign p q lam2 *
          (weylDenom p q z * (chamberSign p q nu2 * hcRegChar p q nu2 z)) =
        (chamberSign p q lam2 * chamberSign p q nu2) *
          (weylDenom p q z * hcRegChar p q nu2 z) by ring, denom_mul_char p q nu2 hz]
      ring
  have heps : chamberSign p q lam2 * chamberSign p q mu2 = ((eps : ℤ) : ℂ) := by
    simp [chamberSign, eps, sL, sR]
  rw [hstep lam2, hstep mu2, chamberSign_sq, one_mul, heps] at hmulD
  exact hneq (mul_left_cancel₀ (unitarySign_ne_zero p q) hmulD)

/-- Equality of coordinate multisets for two tuples in `Fin (p + q) → ℤ`. -/
def InfCharMatch (p q : ℕ) (lam2 mu2 : Fin (p + q) → ℤ) : Prop :=
  Finset.univ.val.map lam2 = Finset.univ.val.map mu2

/-- Decidable instance for `InfCharMatch`. -/
scoped instance instDecInfChar (p q : ℕ) (lam2 mu2 : Fin (p + q) → ℤ) :
    Decidable (InfCharMatch p q lam2 mu2) :=
  inferInstanceAs (Decidable (Finset.univ.val.map lam2 = Finset.univ.val.map mu2))

/-- Reflexivity of `InfCharMatch`. -/
@[scoped simp] theorem infChar_refl (p q : ℕ) (lam2 : Fin (p + q) → ℤ) :
    InfCharMatch p q lam2 lam2 := rfl

private theorem eq_of_mono_map_eq {m : ℕ} {f g : Fin m → ℤ} (hf : Monotone f) (hg : Monotone g)
    (hm : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  induction m with
  | zero => exact funext fun i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ k ih =>
    let z0 : Fin (k + 1) := 0
    obtain ⟨j₁, _, hj₁⟩ := Multiset.mem_map.mp
      (hm ▸ Multiset.mem_map_of_mem f (Finset.mem_val.mpr (Finset.mem_univ z0)))
    obtain ⟨j₂, _, hj₂⟩ := Multiset.mem_map.mp
      (hm.symm ▸ Multiset.mem_map_of_mem g (Finset.mem_val.mpr (Finset.mem_univ z0)))
    have h0 : f z0 = g z0 := le_antisymm (hj₂ ▸ hf (Fin.zero_le j₂)) (hj₁ ▸ hg (Fin.zero_le j₁))
    have huniv : ∀ h : Fin (k + 1) → ℤ,
        Finset.univ.val.map h = h z0 ::ₘ Finset.univ.val.map (fun x : Fin k => h x.succ) :=
      fun h => by
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
        rfl
    rw [huniv f, huniv g, h0] at hm
    have htail := ih (fun _ _ hab => hf (Fin.succ_le_succ_iff.mpr hab))
      (fun _ _ hab => hg (Fin.succ_le_succ_iff.mpr hab)) ((Multiset.cons_inj_right (g z0)).mp hm)
    exact funext fun i => Fin.cases h0 (fun j => congrFun htail j) i

private theorem map_univ_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (f : Fin n → ℤ) :
    Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f := by
  have he : Finset.univ.map e.toEmbedding = (Finset.univ : Finset (Fin n)) := by
    ext x
    simp
  have hv : Multiset.map e Finset.univ.val = Finset.univ.val := congrArg Finset.val he
  rw [← Multiset.map_map, hv]

/-- Two tuples in `Fin (p + q) → ℤ` have the same coordinate multiset (`InfCharMatch`) if and
only if they lie in the same `Perm (Fin (p + q))`-orbit under `actPermParam`. -/
theorem infChar_perm (p q : ℕ) (lam2 mu2 : Fin (p + q) → ℤ) :
    InfCharMatch p q lam2 mu2 ↔
      ∃ w : Equiv.Perm (Fin (p + q)), mu2 = actPermParam w lam2 := by
  refine ⟨fun hm => ?_, fun ⟨w, hw⟩ => hw ▸ (map_univ_perm w.symm lam2).symm⟩
  let s₁ := Tuple.sort lam2
  let s₂ := Tuple.sort mu2
  have hmap : Finset.univ.val.map (lam2 ∘ s₁) = Finset.univ.val.map (mu2 ∘ s₂) := by
    rw [map_univ_perm s₁ lam2, map_univ_perm s₂ mu2]
    exact hm
  have heq := eq_of_mono_map_eq (Tuple.monotone_sort lam2) (Tuple.monotone_sort mu2) hmap
  refine ⟨s₂ * s₁.symm, funext fun i => ?_⟩
  have hi : lam2 (s₁ (s₂.symm i)) = mu2 (s₂ (s₂.symm i)) := congrFun heq (s₂.symm i)
  rw [Equiv.apply_symm_apply] at hi
  exact hi.symm

/-- Degree-`d` Newton / Casimir symmetric power-sum invariant `∑ i, (lam2 i)^d`. -/
def casimirSum (p q d : ℕ) (lam2 : Fin (p + q) → ℤ) : ℤ := ∑ i : Fin (p + q), (lam2 i) ^ d

/-- Invariance of all radial Casimir power sums under `InfCharMatch`. -/
theorem casimirSum_eq (p q d : ℕ) {lam2 mu2 : Fin (p + q) → ℤ} (h : InfCharMatch p q lam2 mu2) :
    casimirSum p q d lam2 = casimirSum p q d mu2 := by
  obtain ⟨w, rfl⟩ := (infChar_perm p q lam2 mu2).mp h
  exact (Equiv.sum_comp w.symm (fun i => (lam2 i) ^ d)).symm
/-! ### 5. Closed Ground Verifications (`U(1, 1)` & `U(2, 1)`) and Sharpness Counterexamples -/

/-- Holomorphic discrete-series twice-parameter `(3, 1)` on `U(1, 1)`. -/
def u11HoloLam : Fin (1 + 1) → ℤ := ![3, 1]

/-- Antiholomorphic discrete-series twice-parameter `(1, 3)` on `U(1, 1)`. -/
def u11AntiLam : Fin (1 + 1) → ℤ := ![1, 3]

/-- Sample unit-circle regular torus point `(1, i)` on `U(1, 1)`. -/
def u11SampleZ : Fin (1 + 1) → ℂ := ![1, Complex.I]

/-- Unitary Harish-Chandra sign `-1` and chamber count `2` on `U(1, 1)`. -/
theorem sign_u11 : hcUnitarySign 1 1 = -1 ∧ choose (1 + 1) 1 = 2 :=
  ⟨by simp [hcUnitarySign], by decide⟩

/-- Both `u11HoloLam` and `u11AntiLam` are valid `U(1, 1)` chamber parameters. -/
theorem chamber_u11Pair : IsChamberParam 1 1 u11HoloLam ∧ IsChamberParam 1 1 u11AntiLam :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- `u11HoloLam` and `u11AntiLam` have the same coordinate multiset (`InfCharMatch`). -/
theorem infChar_u11 : InfCharMatch 1 1 u11HoloLam u11AntiLam := by decide

/-- Orthogonality and unit self-norm of the `U(1, 1)` discrete-series numerators. -/
theorem orthog_u11 : altCharInner 1 1 u11HoloLam u11AntiLam = 0 ∧
    altCharInner 1 1 u11HoloLam u11HoloLam = 1 :=
  ⟨altInner_orthog 1 1 chamber_u11Pair.1 chamber_u11Pair.2 (by decide),
    by simpa using altInner_self 1 1 chamber_u11Pair.1.1 chamber_u11Pair.1.2.1⟩

/-- `u11SampleZ = (1, i)` lies in `IsUnitTorus 1 1`. -/
theorem unitTorus_u11 : IsUnitTorus 1 1 u11SampleZ := by
  have h : ∀ k : Fin (1 + 1),
      ‖u11SampleZ k‖ = 1 ∧ (u11SampleZ k).re = ((![1, 0] : Fin (1 + 1) → ℤ) k : ℝ) := by
    intro k
    fin_cases k
    · simp [u11SampleZ]
    · simp [u11SampleZ]
  refine ⟨fun i => (h i).1, fun i j hij => (by decide : StrictAnti (![1, 0] : Fin 2 → ℤ)).injective
    (Int.cast_injective (by rw [← (h i).2, ← (h j).2, hij]))⟩

/-- Holomorphic discrete-series twice-parameter `(4, 2, 0)` on `U(2, 1)`. -/
def u21HoloLam : Fin (2 + 1) → ℤ := ![4, 2, 0]

/-- Middle non-holomorphic discrete-series twice-parameter `(4, 0, 2)` on `U(2, 1)`. -/
def u21MidLam : Fin (2 + 1) → ℤ := ![4, 0, 2]

/-- Antiholomorphic discrete-series twice-parameter `(2, 0, 4)` on `U(2, 1)`. -/
def u21AntiLam : Fin (2 + 1) → ℤ := ![2, 0, 4]

/-- Sample unit-circle regular torus point `(1, i, -1)` on `U(2, 1)`. -/
def u21SampleZ : Fin (2 + 1) → ℂ := ![1, Complex.I, -1]

/-- Unitary Harish-Chandra sign `+1`, chamber count `3`, and orbit size `3` on `U(2, 1)`. -/
theorem sign_u21 : hcUnitarySign 2 1 = 1 ∧ choose (2 + 1) 2 = 3 ∧
    (orbitChambers 2 1 u21HoloLam).card = 3 :=
  ⟨by simp [hcUnitarySign], by decide, by
    rw [card_orbitChambers 2 1 (by decide : StrictAnti u21HoloLam)]
    decide⟩

/-- `u21HoloLam`, `u21MidLam`, and `u21AntiLam` are all valid `U(2, 1)` chamber parameters. -/
theorem chamber_u21Triple : IsChamberParam 2 1 u21HoloLam ∧ IsChamberParam 2 1 u21MidLam ∧
    IsChamberParam 2 1 u21AntiLam :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩

/-- Orthogonality and self-norm `|W_K| = 2! 1! = 2` on `U(2, 1)`. -/
theorem orthog_u21 : altCharInner 2 1 u21MidLam u21MidLam = 2 ∧
    altCharInner 2 1 u21HoloLam u21MidLam = 0 ∧ altCharInner 2 1 u21MidLam u21AntiLam = 0 := by
  obtain ⟨hH, hM, hA⟩ := chamber_u21Triple
  refine ⟨by simpa using altInner_self 2 1 hM.1 hM.2.1,
    altInner_orthog 2 1 hH hM (by decide), altInner_orthog 2 1 hM hA (by decide)⟩

/-- `u21SampleZ = (1, i, -1)` lies in `IsUnitTorus 2 1`. -/
theorem unitTorus_u21 : IsUnitTorus 2 1 u21SampleZ := by
  have h : ∀ k : Fin (2 + 1), ‖u21SampleZ k‖ = 1 ∧
      2 * (u21SampleZ k).re + (u21SampleZ k).im = ((![2, 1, -2] : Fin (2 + 1) → ℤ) k : ℝ) := by
    intro k
    fin_cases k
    · norm_num [u21SampleZ]
    · norm_num [u21SampleZ]
    · norm_num [u21SampleZ]
  refine ⟨fun i => (h i).1, fun i j hij =>
    (by decide : StrictAnti (![2, 1, -2] : Fin 3 → ℤ)).injective
      (Int.cast_injective (by rw [← (h i).2, ← (h j).2, hij]))⟩

/-- Closed ground witness for `IsBlockPreserving` on `U(2, 1)`. -/
theorem block_u21Swap :
    IsBlockPreserving 2 1 (embedCompactWeyl 2 1 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) 1) :=
  isBlock_embed 2 1 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) 1

private theorem vanish_of_neg {p q : ℕ} (lam2 : Fin (p + q) → ℤ) (z : Fin (p + q) → ℂ)
    (hneg : hcNumerator p q lam2 z = -hcNumerator p q lam2 z) :
    hcNumerator p q lam2 z = 0 ∧ hcRegChar p q lam2 z = 0 := by
  have h2 : (2 : ℂ) * hcNumerator p q lam2 z = 0 := by linear_combination hneg
  have hzero : hcNumerator p q lam2 z = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨hzero, ?_⟩
  by_cases hd : weylDenom p q z = 0
  · exact hcRegChar_of_zero lam2 hd
  · rw [hcRegChar_of_ne lam2 hd, hzero, mul_zero, zero_div]

/-- **Sharpness (i — Singular Compact Root Vanishing on `U(p)`)**. -/
theorem vanish_leftSing (p q : ℕ) {lam2 : Fin (p + q) → ℤ} {a b : Fin p} (hab : a ≠ b)
    (heq : lam2 (Fin.castAdd q a) = lam2 (Fin.castAdd q b)) (z : Fin (p + q) → ℂ) :
    hcNumerator p q lam2 z = 0 ∧ hcRegChar p q lam2 z = 0 := by
  have hfix : actCompactParam p q (Equiv.swap a b) 1 lam2 = lam2 := funext fun i => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl c =>
      simp only [finSumFinEquiv_apply_left, actCompact_left, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs with hca hcb
      · rw [hca, heq]
      · rw [hcb, heq]
      · rfl
    | inr d =>
      simp only [finSumFinEquiv_apply_right, actCompact_right]
      rfl
  have hnum := hcNumerator_param p q (Equiv.swap a b) 1 lam2 z
  rw [hfix, Equiv.Perm.sign_swap hab, map_one] at hnum
  exact vanish_of_neg lam2 z (by simpa using hnum)

/-- **Sharpness (i' — Singular Compact Root Vanishing on `U(q)`)**. -/
theorem vanish_rightSing (p q : ℕ) {lam2 : Fin (p + q) → ℤ} {c d : Fin q} (hcd : c ≠ d)
    (heq : lam2 (Fin.natAdd p c) = lam2 (Fin.natAdd p d)) (z : Fin (p + q) → ℂ) :
    hcNumerator p q lam2 z = 0 ∧ hcRegChar p q lam2 z = 0 := by
  have hfix : actCompactParam p q 1 (Equiv.swap c d) lam2 = lam2 := funext fun i => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a =>
      simp only [finSumFinEquiv_apply_left, actCompact_left]
      rfl
    | inr b =>
      simp only [finSumFinEquiv_apply_right, actCompact_right, Equiv.symm_swap,
        Equiv.swap_apply_def]
      split_ifs with hbc hbd
      · rw [hbc, heq]
      · rw [hbd, heq]
      · rfl
  have hnum := hcNumerator_param p q 1 (Equiv.swap c d) lam2 z
  rw [hfix, Equiv.Perm.sign_swap hcd, map_one] at hnum
  exact vanish_of_neg lam2 z (by simpa using hnum)

/-- **Sharpness (ii — Non-`W_K`-Dominant Transposition Sign Swap)** by `-1`. -/
theorem swap_leftSign (p q : ℕ) {a b : Fin p} (hab : a ≠ b) (lam2 : Fin (p + q) → ℤ)
    (z : Fin (p + q) → ℂ) :
    hcRegChar p q (actCompactParam p q (Equiv.swap a b) 1 lam2) z = -hcRegChar p q lam2 z := by
  have h := regChar_param p q (Equiv.swap a b) 1 lam2 z
  rw [Equiv.Perm.sign_swap hab, map_one] at h
  simpa using h

/-- **Sharpness (iii — Torus Root-Wall Vanishing)**: `z i = z j` (`i ≠ j`) makes `weylDenom = 0`. -/
theorem vanish_torusWall (p q : ℕ) {z : Fin (p + q) → ℂ} {i j : Fin (p + q)} (hij : i ≠ j)
    (heq : z i = z j) : weylDenom p q z = 0 ∧ ¬ IsRegularTorus p q z := by
  have hnot_inj : ¬ Function.Injective z := fun hinj => hij (hinj heq)
  refine ⟨?_, fun hreg => hnot_inj hreg.2⟩
  by_contra hnz
  exact hnot_inj ((weylDenom_iff p q z).mp hnz)

/-- Concrete parameter-wall and chamber-swap sharpness verification on `U(2, 1)`. -/
theorem sharpness_u21Param :
    ¬ IsRegularHC 2 1 ![2, 2, 0] ∧
      (∀ z, hcNumerator 2 1 ![2, 2, 0] z = 0) ∧
      ¬ IsCompactDominant 2 1 ![2, 4, 0] ∧
      (∀ z, hcRegChar 2 1 ![2, 4, 0] z = -hcRegChar 2 1 u21HoloLam z) := by
  refine ⟨by decide, fun z => (vanish_leftSing 2 1 (a := 0) (b := 1) (by decide) rfl z).1,
    by decide, fun z => ?_⟩
  have hswap : (![2, 4, 0] : Fin (2 + 1) → ℤ) =
      actCompactParam 2 1 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) 1 u21HoloLam := by
    ext i
    fin_cases i
    · decide
    · decide
    · decide
  rw [hswap]
  exact swap_leftSign 2 1 (by decide) u21HoloLam z

/-- Concrete torus root-wall sharpness verification on `U(2, 1)`. -/
theorem sharpness_u21Wall :
    ¬ IsRegularTorus 2 1 ![1, 1, Complex.I] ∧ weylDenom 2 1 ![1, 1, Complex.I] = 0 := by
  have hw := vanish_torusWall 2 1 (z := ![1, 1, Complex.I]) (i := 0) (j := 1) (by decide) rfl
  exact ⟨hw.2, hw.1⟩

end RepresentationTheory.RealReductive.UnitaryDiscreteExhaustion
