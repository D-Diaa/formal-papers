module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Balavoine's Graded Lie Bracket and Maurer–Cartan Theory for Left Leibniz Algebras
Balavoine's graded right pre-Lie circle product, graded Lie bracket, and Maurer–Cartan
characterization of left Leibniz `R`-algebras on an `R`-module `M` (Balavoine, Contemp. Math.
202, 1997; Loday–Pirashvili, Math. Ann. 296, 1993).
## Main declarations
- `LeftLeibnizAlgebra.IsShuffle`, `LeftLeibnizAlgebra.shuffles`,
  `LeftLeibnizAlgebra.BalavoineCochain`, `LeftLeibnizAlgebra.balavoineCircle`,
  `LeftLeibnizAlgebra.balavoineCircle_preLie`, `LeftLeibnizAlgebra.balavoineBracket`,
  `LeftLeibnizAlgebra.balavoineBracket_swap`, `LeftLeibnizAlgebra.balavoineBracket_jacobi`,
  `LeftLeibnizAlgebra.balavoineBracket_jacobi_cyclic`,
  `LeftLeibnizAlgebra.bilinearEquivCochainOne`, `LeftLeibnizAlgebra.maurerCartanOfAlgebra`,
  `LeftLeibnizAlgebra.balavoineBracket_self_eq_zero_iff_leibniz`,
  `LeftLeibnizAlgebra.leftLeibnizAlgebraEquivMaurerCartan`.
## Source correspondence & errata
`Balavoine.tex`: `\label{def:balavoine-shuffles}`, `\label{def:balavoine-circle}`,
`\label{thm:balavoine-pre-lie}`, `\label{thm:balavoine-graded-lie}`,
`\label{thm:balavoine-maurer-cartan}`, `\label{prop:balavoine-witnesses}`. Errata: None.
-/

public section
universe u v
namespace LeftLeibnizAlgebra
/-- A permutation `σ` of `Fin (p + q)` is a `(p, q)`-shuffle if it is strictly monotone on both
`Fin.castAdd q` and `Fin.natAdd p`. -/
def IsShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  StrictMono (fun a : Fin p ↦ σ (Fin.castAdd q a)) ∧
    StrictMono (fun b : Fin q ↦ σ (Fin.natAdd p b))

theorem isShuffle_def (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) :
    IsShuffle p q σ = (StrictMono (fun a : Fin p ↦ σ (Fin.castAdd q a)) ∧
      StrictMono (fun b : Fin q ↦ σ (Fin.natAdd p b))) := by rfl

@[grind =] theorem isShuffle_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    IsShuffle p q σ ↔ StrictMono (fun a : Fin p ↦ σ (Fin.castAdd q a)) ∧
      StrictMono (fun b : Fin q ↦ σ (Fin.natAdd p b)) := by rw [isShuffle_def]

@[simp] theorem isShuffle_one (p q : ℕ) : IsShuffle p q 1 :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ by rw [← Fin.val_fin_lt] at h ⊢; simp; omega⟩

/-- The finite set `Sh(p, q)` of all `(p, q)`-shuffles in `Equiv.Perm (Fin (p + q))`. -/
def shuffles (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter fun σ ↦ (∀ a₁ a₂ : Fin p, a₁ < a₂ → σ (Fin.castAdd q a₁) <
    σ (Fin.castAdd q a₂)) ∧ (∀ b₁ b₂ : Fin q, b₁ < b₂ → σ (Fin.natAdd p b₁) < σ (Fin.natAdd p b₂))

@[simp, grind =] theorem mem_shuffles_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    σ ∈ shuffles p q ↔ IsShuffle p q σ := by simp [shuffles, isShuffle_iff, StrictMono]

private lemma oUniq_eq {K d : ℕ} {S : Finset (Fin K)} (hS : S.card = d) {f₁ f₂ : Fin d → Fin K}
    (h₁ : ∀ i, f₁ i ∈ S) (hm₁ : StrictMono f₁) (h₂ : ∀ i, f₂ i ∈ S) (hm₂ : StrictMono f₂)
    (i : Fin d) : f₁ i = f₂ i := congrFun
  ((Finset.orderEmbOfFin_unique hS h₁ hm₁).trans (Finset.orderEmbOfFin_unique hS h₂ hm₂).symm) i

private lemma eq_one_of_strictMono {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : StrictMono σ) : σ = 1 :=
  Equiv.Perm.ext fun i ↦ Fin.ext <| congrArg Fin.val <| oUniq_eq (Fintype.card_fin n)
    (fun _ ↦ Finset.mem_univ _) hσ (fun _ ↦ Finset.mem_univ _) strictMono_id i

@[simp] theorem shuffles_zero_right (p : ℕ) : shuffles p 0 = {1} := by
  ext σ; simp only [mem_shuffles_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ eq_one_of_strictMono fun _ _ hab ↦ h.1 hab, fun h ↦ h ▸ isShuffle_one p 0⟩

@[simp] theorem shuffles_zero_left (q : ℕ) : shuffles 0 q = {1} := by
  ext σ; simp only [mem_shuffles_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ eq_one_of_strictMono fun a b hab ↦ ?_, fun h ↦ h ▸ isShuffle_one 0 q⟩
  have h0 (c : Fin (0 + q)) : Fin.natAdd 0 (⟨c.val, by omega⟩ : Fin q) = c := Fin.ext (by simp)
  simpa only [h0] using h.2 (show (⟨a.val, by omega⟩ : Fin q) < ⟨b.val, by omega⟩ from hab)

@[simp] theorem shuffles_one_one : shuffles 1 1 = Finset.univ := by
  ext σ; simp only [mem_shuffles_iff, Finset.mem_univ, iff_true, isShuffle_iff]
  exact ⟨Subsingleton.strictMono _, Subsingleton.strictMono _⟩
section InnerArgs
variable {M : Type v}
/-- Inner `(n + 1)`-tuple `(x_{σ(i)}, ..., x_{σ(i + n - 1)}, x_{i + n})` in slot `i`. -/
def balavoineInnerArgs {m n : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (i.val + n)))
    (x : Fin (m + n + 1) → M) : Fin (n + 1) → M :=
  Fin.snoc (fun b : Fin n ↦ x ⟨(σ (Fin.natAdd i.val b)).val, by omega⟩) (x ⟨i.val + n, by omega⟩)

@[simp] theorem balavoineInnerArgs_castSucc {m n : ℕ} (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (i.val + n))) (x : Fin (m + n + 1) → M) (b : Fin n) :
    balavoineInnerArgs i σ x b.castSucc = x ⟨(σ (Fin.natAdd i.val b)).val, by omega⟩ :=
  Fin.snoc_castSucc _ _ _

@[simp] theorem balavoineInnerArgs_last {m n : ℕ} (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (i.val + n))) (x : Fin (m + n + 1) → M) :
    balavoineInnerArgs i σ x (Fin.last n) = x ⟨i.val + n, by omega⟩ := Fin.snoc_last _ _
end InnerArgs
/-- A Balavoine cochain of degree `n` on an `R`-module `M` is an `(n + 1)`-multilinear map. -/
abbrev BalavoineCochain (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) : Type v := MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ M) M

theorem card_insert_of_mem_powersetCard_Iio {k n : ℕ} {r : Fin k} {S : Finset (Fin k)}
    (hS : S ∈ (Finset.Iio r).powersetCard n) : (insert r S).card = n + 1 := by
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_Iio.mp (hS.1 h)).false), hS.2]

private lemma card_compl_of_mem_powersetCard_Iio {m n : ℕ} {r : Fin (m + n + 1)} {S : Finset (Fin
    (m + n + 1))} (hS : S ∈ (Finset.Iio r).powersetCard n) : Sᶜ.card = m + 1 := by
  rw [Finset.mem_powersetCard] at hS; rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega
section CircleProduct
open Finset (Iio univ powersetCard orderEmbOfFin orderEmbOfFin_unique orderEmbOfFin_mem
  range_orderEmbOfFin mem_powersetCard mem_Iio mem_insert mem_insert_of_mem mem_compl mem_filter
  mem_map mem_map_of_mem mem_sdiff mem_univ card_map card_compl card_sdiff sdiff_subset
  sdiff_disjoint disjoint_left sum_congr sum_map sum_add_distrib sum_const smul_sum sum_bij
  sum_sigma' card_union_of_disjoint filter_insert filter_union sum_union union_subset union_comm)
open Function (update update_of_ne update_self update_idem update_comm
  update_comp_eq_of_injective update_comp_eq_of_forall_ne)
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
private abbrev BC := BalavoineCochain

private abbrev cIns := @card_insert_of_mem_powersetCard_Iio

private abbrev pIio {k : ℕ} (r : Fin k) (n : ℕ) := (Iio r).powersetCard n

private abbrev mpPC := @Finset.mem_powersetCard

private abbrev oEmb := @Finset.orderEmbOfFin

private abbrev oMem := @Finset.orderEmbOfFin_mem

private abbrev oUniq := @Finset.orderEmbOfFin_unique

/-- Canonical `R`-linear equivalence reindexing the degree of a cochain along `k = l`. -/
def balavoineCochainCongr {k l : ℕ} (h : k = l) :
    BalavoineCochain R M k ≃ₗ[R] BalavoineCochain R M l :=
  MultilinearMap.domDomCongrLinearEquiv R (RingHom.id R) M M (finCongr (congrArg (· + 1) h))

@[simp, grind =] theorem balavoineCochainCongr_apply {k l : ℕ} (h : k = l)
    (f : BalavoineCochain R M k) (x : Fin (l + 1) → M) :
    balavoineCochainCongr h f x = f (fun i ↦ x (Fin.cast (congrArg (· + 1) h) i)) := by rfl

@[simp] theorem balavoineCochainCongr_refl {k : ℕ} (f : BalavoineCochain R M k) :
    balavoineCochainCongr rfl f = f := by ext x; rfl

@[simp] theorem balavoineCochainCongr_trans {k l p : ℕ} (h₁ : k = l) (h₂ : l = p)
    (f : BalavoineCochain R M k) : balavoineCochainCongr h₂ (balavoineCochainCongr h₁ f) =
      balavoineCochainCongr (h₁.trans h₂) f := by ext x; rfl

/-- Outer `(m + 1)`-tuple placing `g (balavoineInnerArgs i σ x)` in slot `i` of `f`. -/
def balavoineOuterArgs {m n : ℕ} (g : BalavoineCochain R M n) (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (i.val + n))) (x : Fin (m + n + 1) → M) (k : Fin (m + 1)) : M :=
  if hk : k.val < i.val then x ⟨(σ (Fin.castAdd n ⟨k.val, hk⟩)).val, by omega⟩
  else if k = i then g (balavoineInnerArgs i σ x) else x ⟨k.val + n, by omega⟩

@[simp] theorem balavoineOuterArgs_of_lt {m n : ℕ} (g : BalavoineCochain R M n) (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (i.val + n))) (x : Fin (m + n + 1) → M) {k : Fin (m + 1)} (hk : k < i) :
    balavoineOuterArgs g i σ x k = x ⟨(σ (Fin.castAdd n ⟨k.val, hk⟩)).val, by omega⟩ := by
  simp [balavoineOuterArgs, show k.val < i.val from hk]

@[simp] theorem balavoineOuterArgs_self {m n : ℕ} (g : BalavoineCochain R M n) (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (i.val + n))) (x : Fin (m + n + 1) → M) :
    balavoineOuterArgs g i σ x i = g (balavoineInnerArgs i σ x) := by simp [balavoineOuterArgs]

@[simp] theorem balavoineOuterArgs_of_gt {m n : ℕ} (g : BalavoineCochain R M n) (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (i.val + n))) (x : Fin (m + n + 1) → M) {k : Fin (m + 1)} (hk : i < k) :
    balavoineOuterArgs g i σ x k = x ⟨k.val + n, by omega⟩ := by
  simp [balavoineOuterArgs, Nat.not_lt.mpr hk.le, hk.ne']

private abbrev iArgs := @balavoineInnerArgs M

private abbrev oArgs := @balavoineOuterArgs R M _ _ _

private lemma cCompl {m L N : ℕ} (hLN : m + L = N) {r : Fin (N + 1)} {U : Finset (Fin (N + 1))}
    (hU : U ∈ pIio r L) : Uᶜ.card = m + 1 := by
  subst hLN; exact card_compl_of_mem_powersetCard_Iio hU

private abbrev insEmb {k n : ℕ} {r : Fin k} {S : Finset (Fin k)} (hS : S ∈ pIio r n) :
    Fin (n + 1) ↪o Fin k := oEmb (insert r S) (cIns hS)

private abbrev complEmb {m L N : ℕ} (hLN : m + L = N) {r : Fin (N + 1)} {S : Finset (Fin (N + 1))}
    (hS : S ∈ pIio r L) : Fin (m + 1) ↪o Fin (N + 1) := oEmb Sᶜ (cCompl hLN hS)

private def insEv {m n : ℕ} (f : BC R M m) (g : BC R M n) (r : Fin (m + n + 1))
    (S : Finset (Fin (m + n + 1))) (hS : S ∈ pIio r n) (x : Fin (m + n + 1) → M) : M :=
  f (update x r (g (x ∘ insEmb hS)) ∘ complEmb rfl hS)

private lemma notMem_of_pIio {k n : ℕ} {r : Fin k} {S : Finset (Fin k)} (hS : S ∈ pIio r n) :
    r ∈ Sᶜ := mem_compl.mpr fun h ↦ (mem_Iio.mp ((mpPC.mp hS).1 h)).false

private lemma mem_oRange {K d : ℕ} {A : Finset (Fin K)} (hA : A.card = d) {v : Fin K}
    (hv : v ∈ A) : v ∈ Set.range (oEmb A hA) := by rwa [range_orderEmbOfFin]

private noncomputable def slotLM {m L N : ℕ} (hLN : m + L = N) (f : BC R M m) (r : Fin (N + 1))
    (S : Finset (Fin (N + 1))) (hS : S ∈ pIio r L) (x : Fin (N + 1) → M) : M →ₗ[R] M :=
  f.toLinearMap (x ∘ complEmb hLN hS) (Set.mem_range.mp
    (mem_oRange (cCompl hLN hS) (notMem_of_pIio hS))).choose

private lemma slotLM_apply {m L N : ℕ} (hLN : m + L = N) (f : BC R M m) (r : Fin (N + 1))
    {S : Finset (Fin (N + 1))} (hS : S ∈ pIio r L) (x : Fin (N + 1) → M) (w : M) :
    f (update x r w ∘ complEmb hLN hS) = slotLM hLN f r S hS x w := by
  have hk := (Set.mem_range.mp (mem_oRange (cCompl hLN hS) (notMem_of_pIio hS))).choose_spec
  rw [slotLM, MultilinearMap.toLinearMap_apply,
    ← update_comp_eq_of_injective x (complEmb hLN hS).injective, hk]

private lemma insEv_upd {m n : ℕ} (g : BC R M n) (r : Fin (m + n + 1))
    (S : Finset (Fin (m + n + 1))) (hS : S ∈ pIio r n) (x : Fin (m + n + 1) → M)
    (p : Fin (m + n + 1)) : (∃ b₀ kr, ∀ (f : BC R M m) w, insEv f g r S hS (update x p w) =
        f (update (x ∘ complEmb rfl hS) kr (g (update (x ∘ insEmb hS) b₀ w)))) ∨
      ∃ k₀, ∀ (f : BC R M m) w, insEv f g r S hS (update x p w) =
        f (update (update x r (g (x ∘ insEmb hS)) ∘ complEmb rfl hS) k₀ w) := by
  set eI := insEmb hS; set eC := complEmb rfl hS
  obtain ⟨kr, hkr⟩ := mem_oRange (cCompl rfl hS) (notMem_of_pIio hS)
  by_cases hp : p ∈ insert r S
  · obtain ⟨b₀, hb₀⟩ := mem_oRange (cIns hS) hp; refine Or.inl ⟨b₀, kr, fun f w ↦ congrArg f ?_⟩
    change update (update x p w) r (g (update x p w ∘ eI)) ∘ eC = _
    rw [← hb₀, update_comp_eq_of_injective x eI.injective b₀ w, hb₀]
    rcases mem_insert.mp hp with rfl | hpS
    · rw [update_idem, ← hkr, update_comp_eq_of_injective x eC.injective]
    · rw [← hkr, update_comp_eq_of_injective _ eC.injective, update_comp_eq_of_forall_ne x w
        fun k (heq : eC k = p) ↦ mem_compl.mp (oMem _ _ k) (heq ▸ hpS)]
  · obtain ⟨k₀, hk₀⟩ := mem_oRange (cCompl rfl hS) (mem_compl.mpr (hp ∘ mem_insert_of_mem))
    refine Or.inr ⟨k₀, fun f w ↦ congrArg f ?_⟩
    change update (update x p w) r (g (update x p w ∘ eI)) ∘ eC = _
    rw [update_comp_eq_of_forall_ne x w (fun b (h : eI b = p) ↦ hp (h ▸ oMem _ _ b)),
      update_comm (fun h : p = r ↦ hp (mem_insert.mpr (Or.inl h))), ← hk₀,
      update_comp_eq_of_injective _ eC.injective]

private def insML {m n : ℕ} (f : BC R M m) (g : BC R M n) (r : Fin (m + n + 1))
    (S : Finset (Fin (m + n + 1))) (hS : S ∈ pIio r n) : BC R M (m + n) where
  toFun := insEv f g r S hS
  map_update_add' {d} x p _ _ := by
    rcases Subsingleton.elim d (instDecidableEqFin _) with rfl
    rcases insEv_upd (R := R) g r S hS x p with ⟨_, _, h⟩ | ⟨_, h⟩ <;>
      simp [h, g.map_update_add, f.map_update_add]
  map_update_smul' {d} x p _ _ := by
    rcases Subsingleton.elim d (instDecidableEqFin _) with rfl
    rcases insEv_upd (R := R) g r S hS x p with ⟨_, _, h⟩ | ⟨_, h⟩ <;>
      simp [h, g.map_update_smul, f.map_update_smul]

private lemma pow_even {a b : ℕ} (h : (a + b) % 2 = 0) : (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have h1 : (-1 : ℤ) ^ a * (-1 : ℤ) ^ b = 1 := by
    rw [← pow_add, ← Nat.div_add_mod (a + b) 2, h, add_zero, pow_mul]; norm_num
  have h2 : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simpa only [mul_assoc, h2, mul_one, one_mul] using congrArg (· * (-1 : ℤ) ^ b) h1

private lemma sum_fin_add (p q : ℕ) :
    ∑ u : Fin (p + q), u.val = (∑ a : Fin p, a.val) + p * q + ∑ b : Fin q, b.val := by
  rw [Fin.sum_univ_add]; simp only [Fin.val_castAdd, Fin.val_natAdd, sum_add_distrib, sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma map_flt_eq {K₁ K₂ : ℕ} (e : Fin K₁ ↪ Fin K₂) {B : Finset (Fin K₂)}
    (hB : ∀ v ∈ B, v ∈ Set.range e) : (univ.filter fun a ↦ e a ∈ B).map e = B := by
  ext v; simp only [mem_map, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hv ↦ let ⟨a, ha⟩ := hB v hv; ⟨a, ha ▸ hv, ha⟩⟩

private lemma innerShuf_eq {m n : ℕ} (f : BC R M m) (g : BC R M n) (x : Fin (m + n + 1) → M)
    (i : Fin (m + 1)) : (-1 : ℤ) ^ (i.val * n) •
        ∑ σ ∈ shuffles i.val n, (Equiv.Perm.sign σ : ℤ) • f (oArgs g i σ x) =
      ∑ S ∈ (pIio (⟨i.val + n, by omega⟩ : Fin (m + n + 1)) n).attach,
        (-1 : ℤ) ^ ((∑ s ∈ S.1, s.val) + ∑ b : Fin n, b.val) •
          insEv f g ⟨i.val + n, by omega⟩ S.1 S.2 x := by
  set r : Fin (m + n + 1) := ⟨i.val + n, by omega⟩
  let emb : Fin (i.val + n) ↪ Fin (m + n + 1) :=
    ⟨fun u ↦ ⟨u.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let rE (σ : Equiv.Perm (Fin (i.val + n))) : Fin n ↪ Fin (i.val + n) :=
    ⟨fun b ↦ σ (Fin.natAdd i.val b), σ.injective.comp (Fin.natAdd_injective n i.val)⟩
  let mkS (σ : Equiv.Perm (Fin (i.val + n))) := (univ.map (rE σ)).map emb
  have hmk (σ) : mkS σ ∈ pIio r n := mpPC.mpr
    ⟨fun v hv ↦ by rcases mem_map.mp hv with ⟨u, _, rfl⟩; exact mem_Iio.mpr u.2, by simp [mkS]⟩
  rw [smul_sum]
  refine sum_bij (fun σ _ ↦ ⟨mkS σ, hmk σ⟩) (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [mem_shuffles_iff, isShuffle_iff] at hσ₁ hσ₂
    have hm : univ.map (rE σ₁) = univ.map (rE σ₂) := Finset.map_inj.mp (Subtype.mk.inj heq)
    set S₀ := univ.map (rE σ₂)
    have hlm (σ) (hS : univ.map (rE σ) = S₀) (a : Fin i.val) : σ (Fin.castAdd n a) ∈ S₀ᶜ := by
      rw [← hS, mem_compl]; simp only [mem_map, mem_univ, true_and, rE,
        Function.Embedding.coeFn_mk, σ.injective.eq_iff]
      rintro ⟨b, hb⟩; have := congrArg Fin.val hb; simp at this; omega
    have hSc : S₀ᶜ.card = i.val := by rw [card_compl, Fintype.card_fin]; simp [S₀]
    ext u; exact Fin.addCases (fun a ↦ congrArg Fin.val (oUniq_eq hSc (hlm σ₁ hm) hσ₁.1
      (hlm σ₂ rfl) hσ₂.1 a)) (fun b ↦ congrArg Fin.val (oUniq_eq (by simp)
      (fun b ↦ hm ▸ mem_map_of_mem _ (mem_univ b)) hσ₁.2 (fun b ↦ mem_map_of_mem _ (mem_univ b))
      hσ₂.2 b)) u
  · intro S _; let S₀ := univ.filter fun u : Fin (i.val + n) ↦ emb u ∈ S.1
    have hp : S₀.map emb = S.1 := map_flt_eq emb fun v hv ↦
      ⟨⟨v.val, (mem_Iio.mp ((mpPC.mp S.2).1 hv) : v < r)⟩, Fin.ext rfl⟩
    have hS₀ : S₀.card = n := by
      have hc := congrArg Finset.card hp; rwa [card_map, (mpPC.mp S.2).2] at hc
    have hS₀c : S₀ᶜ.card = i.val := by rw [card_compl, Fintype.card_fin, hS₀]; omega
    let σ := finSumFinEquiv.symm.trans (finSumEquivOfFinset hS₀c (compl_compl S₀ ▸ hS₀))
    refine ⟨σ, (mem_shuffles_iff.trans isShuffle_iff).mpr ⟨fun _ _ ha ↦ by simpa [σ] using ha,
      fun _ _ hb ↦ by simpa [σ] using hb⟩, Subtype.ext ?_⟩
    rw [← hp]; refine congrArg (Finset.map emb) ?_; ext u
    simp only [rE, σ, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, finSumEquivOfFinset_inr, ← Set.mem_range,
      range_orderEmbOfFin, compl_compl, Finset.mem_coe]
  · intro σ hσ; rw [mem_shuffles_iff, isShuffle_iff] at hσ
    have hsign : (-1 : ℤ) ^ (i.val * n) * (Equiv.Perm.sign σ : ℤ) =
        (-1 : ℤ) ^ ((∑ s ∈ mkS σ, s.val) + ∑ b : Fin n, b.val) := by
      let e := finSumFinEquiv.trans σ
      have hs := TauCeti.sign_shuffle (h := rfl) e (fun _ _ ha ↦ by simpa [e] using hσ.1 ha)
        (fun _ _ hb ↦ by simpa [e] using hσ.2 hb)
      rw [show (finSumFinEquiv.trans (finCongr rfl)).symm.trans e = σ by ext; simp [e, finCongr]]
        at hs
      have hsZ : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ ((∑ a : Fin i.val,
          (σ (Fin.castAdd n a)).val) + ∑ a : Fin i.val, a.val) := by
        simpa [e] using congrArg Units.val hs
      have hms : ∑ s ∈ mkS σ, s.val = ∑ b : Fin n, (σ (Fin.natAdd i.val b)).val := by
        simp [mkS, rE]; rfl
      have hp : (∑ a : Fin i.val, (σ (Fin.castAdd n a)).val) +
          ∑ b : Fin n, (σ (Fin.natAdd i.val b)).val = ∑ u : Fin (i.val + n), u.val := by
        rw [← Equiv.sum_comp σ Fin.val, Fin.sum_univ_add]
      have := sum_fin_add i.val n; rw [hsZ, ← pow_add, hms]; exact pow_even (by omega)
    have hinner : x ∘ insEmb (hmk σ) = iArgs i σ x := by
      let gI : Fin (n + 1) → Fin (m + n + 1) := Fin.snoc (fun b ↦ emb (rE σ b)) r
      have hgm : ∀ b, gI b ∈ insert r (mkS σ) := Fin.lastCases (by simp [gI]) fun b ↦ by
        dsimp only [gI]; rw [Fin.snoc_castSucc]; exact mem_insert_of_mem (mem_map_of_mem emb
          (mem_map_of_mem _ (mem_univ b)))
      have hgmo : StrictMono gI := fun b₁ b₂ hlt ↦ Fin.lastCases
        (fun hlt ↦ absurd hlt (not_lt_of_ge (Fin.le_last b₂))) (fun b₁ hlt ↦ Fin.lastCases
          (fun _ ↦ by dsimp only [gI]; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (rE σ b₁).2)
          (fun b₂ hlt ↦ by dsimp only [gI]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                           exact hσ.2 (Fin.castSucc_lt_castSucc_iff.mp hlt)) b₂ hlt) b₁ hlt
      rw [← oUniq _ hgm hgmo]; ext b
      exact Fin.lastCases (by simp [gI, r]) (fun b ↦ by simp [gI, rE]; rfl) b
    have houter : update x r (g (iArgs i σ x)) ∘ complEmb rfl (hmk σ) = oArgs g i σ x := by
      let fI (k : Fin (m + 1)) : Fin (m + n + 1) :=
        if hk : k < i then emb (σ (Fin.castAdd n ⟨k.val, hk⟩)) else ⟨k.val + n, by omega⟩
      have hfm (k : Fin (m + 1)) : fI k ∈ (mkS σ)ᶜ := mem_compl.mpr <| by
        by_cases hk : k < i
        · simp only [fI, hk, ↓reduceDIte, mkS, mem_map, mem_univ, true_and, emb.injective.eq_iff,
            exists_eq_right, rE, Function.Embedding.coeFn_mk, σ.injective.eq_iff]
          rintro ⟨b, hb⟩; have := congrArg Fin.val hb; simp at this; omega
        · simp only [fI, hk, ↓reduceDIte]; intro hm
          have := mem_Iio.mp ((mpPC.mp (hmk σ)).1 hm); simp only [Fin.lt_def, r] at *; omega
      have hfmo : StrictMono fI := fun k₁ k₂ hlt ↦ Fin.lt_def.mpr <| by
        dsimp only [fI]; by_cases hk₁ : k₁ < i <;> by_cases hk₂ : k₂ < i <;>
          simp only [hk₁, hk₂, ↓reduceDIte]
        · exact hσ.1 hlt
        · change (σ (Fin.castAdd n ⟨k₁.val, hk₁⟩)).val < k₂.val + n
          have := (σ (Fin.castAdd n ⟨k₁.val, hk₁⟩)).2; simp only [Fin.lt_def] at *; omega
        · exact absurd (lt_trans hlt hk₂) hk₁
        · simp only [Fin.lt_def] at *; omega
      rw [← oUniq _ hfm hfmo]; ext k; rcases lt_trichotomy k i with hk | rfl | hk
      · simp only [Function.comp_apply, fI, hk, ↓reduceDIte, balavoineOuterArgs_of_lt _ _ _ _ hk]
        exact update_of_ne (fun h ↦
          ne_of_lt (σ (Fin.castAdd n ⟨k.val, hk⟩)).2 (congrArg Fin.val h)) _ _
      · simp [fI, r]
      · simp only [Function.comp_apply, fI, not_lt_of_gt hk, ↓reduceDIte,
          balavoineOuterArgs_of_gt _ _ _ _ hk]
        exact update_of_ne
          (fun h ↦ by have := congrArg Fin.val h; simp only [Fin.lt_def, r] at *; omega) _ _
    rw [insEv, hinner, houter, smul_smul, hsign]

private lemma shuf_eq_pow {m n : ℕ} (f : BC R M m) (g : BC R M n) (x : Fin (m + n + 1) → M) :
    (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.val * n) •
        ∑ σ ∈ shuffles i.val n, (Equiv.Perm.sign σ : ℤ) • f (oArgs g i σ x)) =
      ∑ r : Fin (m + n + 1), ∑ S ∈ (pIio r n).attach,
        (-1 : ℤ) ^ ((∑ s ∈ S.1, s.val) + ∑ b : Fin n, b.val) • insEv f g r S.1 S.2 x := by
  let sh : Fin (m + 1) ↪ Fin (m + n + 1) :=
    ⟨fun i ↦ ⟨i.val + n, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (univ.map sh)), sum_map]
  · exact sum_congr rfl fun i _ ↦ innerShuf_eq f g x i
  · intro r _ hr
    have hlt : r.val < n := by by_contra hge; exact hr (mem_map.mpr ⟨⟨r.val - n, by omega⟩,
      mem_univ _, Fin.ext (Nat.sub_add_cancel (not_lt.mp hge))⟩)
    have he : pIio r n = ∅ := Finset.powersetCard_eq_empty.mpr (by simpa [Fin.card_Iio] using hlt)
    exact Finset.sum_eq_zero fun S _ ↦ absurd S.2 (by simp [he])

private def insBil {m n : ℕ} (r : Fin (m + n + 1)) (S : Finset (Fin (m + n + 1)))
    (hS : S ∈ pIio r n) : BC R M m →ₗ[R] BC R M n →ₗ[R] BC R M (m + n) :=
  LinearMap.mk₂ R (fun f g ↦ insML f g r S hS) (fun _ _ _ ↦ by ext; rfl) (fun _ _ _ ↦ by ext; rfl)
    (fun f _ _ ↦ by ext x; simp [insML, insEv, slotLM_apply rfl f r hS x])
    (fun c f _ ↦ by ext x; simp [insML, insEv, slotLM_apply rfl f r hS x])

/-- Balavoine's circle product `f ∘ g` of degree-`m` and degree-`n` cochains. -/
def balavoineCircle {m n : ℕ} :
    BalavoineCochain R M m →ₗ[R] BalavoineCochain R M n →ₗ[R] BalavoineCochain R M (m + n) :=
  ∑ r : Fin (m + n + 1), ∑ S ∈ ((Finset.Iio r).powersetCard n).attach,
    (-1 : ℤ) ^ ((∑ s ∈ S.1, s.val) + ∑ b : Fin n, b.val) • insBil r S.1 S.2

@[simp, grind =] theorem balavoineCircle_apply {m n : ℕ} (f : BalavoineCochain R M m)
    (g : BalavoineCochain R M n) (x : Fin (m + n + 1) → M) :
    balavoineCircle f g x = ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.val * n) •
      ∑ σ ∈ shuffles i.val n, (Equiv.Perm.sign σ : ℤ) • f (balavoineOuterArgs g i σ x) := by
  rw [shuf_eq_pow]; simp [balavoineCircle, insBil, insML]

theorem balavoineCircle_eq_sum_powersetCard {m n : ℕ} (f : BalavoineCochain R M m)
    (g : BalavoineCochain R M n) (x : Fin (m + n + 1) → M) :
    balavoineCircle f g x = ∑ r : Fin (m + n + 1), ∑ S ∈ ((Finset.Iio r).powersetCard n).attach,
      (-1 : ℤ) ^ ((∑ s ∈ S.1, s.val) + ∑ b : Fin n, b.val) • f (Function.update x r
        (g (x ∘ (insert r S.1).orderEmbOfFin (card_insert_of_mem_powersetCard_Iio S.2))) ∘
          S.1ᶜ.orderEmbOfFin (by
            rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp S.2).2]
            omega)) := by
  simp [balavoineCircle, insBil, insML, insEv]

theorem balavoineCircle_zero_right {m : ℕ} (f : BalavoineCochain R M m)
    (g : BalavoineCochain R M 0) (x : Fin (m + 1) → M) :
    balavoineCircle f g x = ∑ i : Fin (m + 1), f (Function.update x i (g ![x i])) := by
  rw [balavoineCircle_apply]; refine sum_congr rfl fun i _ ↦ ?_
  simp only [mul_zero, pow_zero, shuffles_zero_right, Finset.sum_singleton, map_one,
    Units.val_one, one_smul]; congr 1; ext k; rcases lt_trichotomy k i with hlt | rfl | hgt
  · simp [balavoineOuterArgs_of_lt _ _ _ _ hlt, update_of_ne hlt.ne]
  · simp only [balavoineOuterArgs_self, update_self]; congr 1; ext b; fin_cases b; rfl
  · simp [balavoineOuterArgs_of_gt _ _ _ _ hgt, update_of_ne hgt.ne']

theorem balavoineCircle_zero_left {n : ℕ} (f : BalavoineCochain R M 0)
    (g : BalavoineCochain R M n) (x : Fin (n + 1) → M) :
    balavoineCircle f g (fun k : Fin (0 + n + 1) ↦ x ⟨k.val, by omega⟩) = f ![g x] := by
  rw [balavoineCircle_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_mul, pow_zero, shuffles_zero_left, Finset.sum_singleton, map_one,
    Units.val_one, one_smul]; congr 1; ext k; fin_cases k
  simp only [Fin.zero_eta, balavoineOuterArgs_self, Matrix.cons_val_zero]; congr 1; ext b
  exact Fin.lastCases (by rw [balavoineInnerArgs_last]; congr 1; ext; simp)
    (fun b ↦ by rw [balavoineInnerArgs_castSucc]; congr 1; ext; simp [Fin.natAdd]) b

theorem balavoineCircle_one_one_apply (f g : BalavoineCochain R M 1) (x y z : M) :
    balavoineCircle f g ![x, y, z] =
      f ![g ![x, y], z] - f ![x, g ![y, z]] + f ![y, g ![x, z]] := by
  have h2 {u v : Fin 2 → M} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
    funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
  rw [balavoineCircle_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_mul, pow_zero, shuffles_zero_left, Finset.sum_singleton, map_one,
    Units.val_one, one_smul, Fin.val_one, one_mul, pow_one, shuffles_one_one]
  change f (oArgs g 0 1 ![x, y, z]) + (-1 : ℤ) • ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin 2))),
    (Equiv.Perm.sign σ : ℤ) • f (oArgs g 1 σ ![x, y, z]) = _
  rw [show (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide), map_one, Equiv.Perm.sign_swap (by decide)]
  rw [show oArgs g 0 1 ![x, y, z] = ![g ![x, y], z] from
      h2 (by dsimp [oArgs]; simp only [balavoineOuterArgs_self]; exact congrArg g (h2 rfl rfl)) rfl,
    show oArgs g 1 1 ![x, y, z] = ![x, g ![y, z]] from
      h2 rfl (by dsimp [oArgs]; simp only [balavoineOuterArgs_self]; exact congrArg g (h2 rfl rfl)),
    show oArgs g 1 (Equiv.swap 0 1) ![x, y, z] = ![y, g ![x, z]] from
      h2 rfl (by dsimp [oArgs]; simp only [balavoineOuterArgs_self]; exact congrArg g (h2 rfl rfl))]
  simp only [Units.val_neg, Units.val_one, one_smul, neg_one_smul, smul_add, smul_neg, neg_neg]
  abel

private abbrev cong := @balavoineCochainCongr R M _ _ _

private abbrev circ := @balavoineCircle R M _ _ _

private lemma emb_congr {K d : ℕ} {A B : Finset (Fin K)} (hA : A.card = d) (hB : B.card = d)
    (hAB : A = B) : (oEmb A hA : Fin d → Fin K) = oEmb B hB := by subst hAB; rfl

private lemma comp_emb {K₁ K₂ d : ℕ} (e : Fin K₁ ↪o Fin K₂) (A : Finset (Fin K₁))
    (hA : A.card = d) (B : Finset (Fin K₂)) (hB : B.card = d) (hm : A.map e.toEmbedding = B) :
    (e : Fin K₁ → Fin K₂) ∘ oEmb A hA = oEmb B hB :=
  oUniq hB (fun i ↦ hm ▸ mem_map_of_mem _ (oMem A hA i))
    (e.strictMono.comp (oEmb A hA).strictMono)

private lemma card_lt_emb {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d) (b : Fin d) :
    (A.filter (· < oEmb A hA b)).card = b.val := by
  have hm : (Iio b).map (oEmb A hA).toEmbedding = A.filter (· < oEmb A hA b) := by
    ext v; simp only [mem_map, mem_Iio, RelEmbedding.coe_toEmbedding, mem_filter]
    refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨oMem A hA a, (oEmb A hA).lt_iff_lt.mpr ha⟩, fun ⟨hv, hlt⟩ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := mem_oRange hA hv; exact ⟨a, (oEmb A hA).lt_iff_lt.mp hlt, rfl⟩
  rw [← hm, card_map, Fin.card_Iio]

private lemma sum_lt_gt {K n p : ℕ} {S T : Finset (Fin K)} (hS : S.card = n) (hT : T.card = p)
    (hd : Disjoint S T) :
    (∑ s ∈ S, (T.filter (· < s)).card) + ∑ t ∈ T, (S.filter (· < t)).card = n * p := by
  have h1 : ∀ s ∈ S, (T.filter (· < s)).card + (T.filter (s < ·)).card = p := fun s hs ↦ by
    rw [← hT, ← Finset.card_filter_add_card_filter_not (s := T) (· < s)]; congr 2; ext t
    simp only [mem_filter, not_lt]; exact ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, hlt.le⟩, fun ⟨ht, hle⟩ ↦ ⟨ht,
      lt_of_le_of_ne hle fun h : s = t ↦ disjoint_left.mp hd (h ▸ hs) ht⟩⟩
  have h2 : ∑ s ∈ S, (T.filter (s < ·)).card = ∑ t ∈ T, (S.filter (· < t)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
  rw [← h2, ← sum_add_distrib, sum_congr rfl h1, sum_const, hS, smul_eq_mul]

private lemma push_pow {K₁ K₂ d : ℕ} (e : Fin K₁ ↪o Fin K₂) {u : Fin K₁} {A : Finset (Fin K₁)}
    (hA : A ∈ pIio u d) : A.map e.toEmbedding ∈ pIio (e u) d := by
  rw [mpPC] at hA ⊢; refine ⟨fun v hv ↦ ?_, (card_map _).trans hA.2⟩
  rcases mem_map.mp hv with ⟨a, ha, rfl⟩
  exact mem_Iio.mpr (e.lt_iff_lt.mpr (mem_Iio.mp (hA.1 ha)))

private lemma pull_pow {K₁ K₂ d : ℕ} (e : Fin K₁ ↪o Fin K₂) {u : Fin K₁} {r : Fin K₂}
    (hu : e u = r) {B : Finset (Fin K₂)} (hB : B ∈ pIio r d) (hr : ∀ v ∈ B, v ∈ Set.range e) :
    (univ.filter (e · ∈ B)).map e.toEmbedding = B ∧ univ.filter (e · ∈ B) ∈ pIio u d := by
  have hm := map_flt_eq e.toEmbedding hr; refine ⟨hm, mpPC.mpr ⟨fun a ha ↦ ?_, ?_⟩⟩
  · have hlt := mem_Iio.mp ((mpPC.mp hB).1 (mem_filter.mp ha).2)
    rw [← hu] at hlt; exact mem_Iio.mpr (e.lt_iff_lt.mp hlt)
  · have hc := congrArg Finset.card hm; rwa [card_map, (mpPC.mp hB).2] at hc

private lemma circle_congr_pow {m L N : ℕ} (hLN : m + L = N) (f : BC R M m) (g : BC R M L)
    (x : Fin (N + 1) → M) : cong hLN (circ f g) x = ∑ r : Fin (N + 1), ∑ U ∈ (pIio r L).attach,
      (-1 : ℤ) ^ ((∑ u ∈ U.1, u.val) + ∑ b : Fin L, b.val) •
        f (update x r (g (x ∘ insEmb U.2)) ∘ complEmb hLN U.2) := by
  subst hLN; simpa using balavoineCircle_eq_sum_powersetCard f g x

private abbrev Quad (N : ℕ) :=
  Fin (N + 1) × Fin (N + 1) × Finset (Fin (N + 1)) × Finset (Fin (N + 1))

private structure ValidQ (n p : ℕ) {N : ℕ} (q : Quad N) : Prop where
  hS : q.2.2.1 ∈ pIio q.1 n
  hT : q.2.2.2 ∈ pIio q.2.1 p
  hrgT : q.1 ∉ q.2.2.2
  hdisj : Disjoint q.2.2.1 q.2.2.2

private def allQ (n p N : ℕ) : Finset (Quad N) :=
  (univ ×ˢ univ ×ˢ univ.powersetCard n ×ˢ univ.powersetCard p).filter fun q ↦
    q.2.2.1 ∈ pIio q.1 n ∧ q.2.2.2 ∈ pIio q.2.1 p ∧ q.1 ∉ q.2.2.2 ∧ Disjoint q.2.2.1 q.2.2.2

private lemma mem_allQ {n p N : ℕ} {q : Quad N} : q ∈ allQ n p N ↔ ValidQ n p q := by
  simp only [allQ, pIio, mem_filter, Finset.mem_product, mem_univ, mem_powersetCard,
    Finset.subset_univ, true_and]
  exact ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ⟨mpPC.mpr h1, mpPC.mpr h2, h3, h4⟩,
    fun h ↦ ⟨⟨(mpPC.mp h.hS).2, (mpPC.mp h.hT).2⟩, mpPC.mp h.hS, mpPC.mp h.hT, h.hrgT, h.hdisj⟩⟩

private lemma cComplU {m n p N : ℕ} (hN : m + n + p = N) {q : Quad N} (hq : ValidQ n p q) :
    (q.2.2.1 ∪ q.2.2.2)ᶜ.card = m + 1 := by
  rw [card_compl, Fintype.card_fin, card_union_of_disjoint hq.hdisj, (mpPC.mp hq.hS).2,
    (mpPC.mp hq.hT).2]; omega

private def qSign (n p : ℕ) {N : ℕ} (S T : Finset (Fin (N + 1))) : ℤ :=
  (-1 : ℤ) ^ ((∑ s ∈ S, s.val) + (∑ a : Fin n, a.val) + (∑ t ∈ T, t.val) +
    (∑ b : Fin p, b.val) + ∑ s ∈ S, (T.filter (· < s)).card)

private def qEv {m n p N : ℕ} (hN : m + n + p = N) (f : BC R M m) (g : BC R M n) (h : BC R M p)
    (x : Fin (N + 1) → M) (q : Quad N) (hq : ValidQ n p q) : M :=
  let H := h (x ∘ insEmb hq.hT)
  qSign n p q.2.2.1 q.2.2.2 • f (update (update x q.2.1 H) q.1
    (g (update x q.2.1 H ∘ insEmb hq.hS)) ∘ oEmb (q.2.2.1 ∪ q.2.2.2)ᶜ (cComplU hN hq))

private noncomputable def qTerm {m n p N : ℕ} (hN : m + n + p = N) (f : BC R M m) (g : BC R M n)
    (h : BC R M p) (x : Fin (N + 1) → M) (q : Quad N) : M :=
  @dite _ (ValidQ n p q) (Classical.propDecidable _) (qEv hN f g h x q) fun _ ↦ 0

private lemma qTerm_eq {m n p N : ℕ} (hN : m + n + p = N) (f : BC R M m) (g : BC R M n)
    (h : BC R M p) (x : Fin (N + 1) → M) {q : Quad N} (hq : ValidQ n p q) :
    qTerm hN f g h x q = qEv hN f g h x q hq := dite_eq_left_of_eq_true (eq_true hq)

private lemma map_compl_emb {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d) (B : Finset (Fin d))
    : Bᶜ.map (oEmb A hA).toEmbedding = A \ B.map (oEmb A hA).toEmbedding := by
  ext v; simp only [mem_map, mem_compl, mem_sdiff, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ⟨oMem A hA a,
    fun ⟨_, hb, h⟩ ↦ ha ((oEmb A hA).injective h ▸ hb)⟩, fun ⟨hv, hnot⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := mem_oRange hA hv; exact ⟨a, fun hB ↦ hnot ⟨a, hB, ha⟩, ha⟩

private lemma leftQ_val {m n p : ℕ} {rh : Fin (m + n + p + 1)} {T : Finset (Fin (m + n + p + 1))}
    (hT : T ∈ pIio rh p) (u : Fin (m + n + 1)) {S₀ : Finset (Fin (m + n + 1))}
    (hS₀ : S₀ ∈ pIio u n) :
    ValidQ n p (complEmb rfl hT u, rh, S₀.map (complEmb rfl hT).toEmbedding, T) :=
  ⟨push_pow (complEmb rfl hT) hS₀, hT, mem_compl.mp (oMem Tᶜ _ u), disjoint_left.mpr fun _ hv ↦ by
    rcases mem_map.mp hv with ⟨a, _, rfl⟩; exact mem_compl.mp (oMem Tᶜ _ a)⟩

private lemma circle_left_Q {m n p : ℕ} (f : BC R M m) (g : BC R M n) (h : BC R M p)
    (x : Fin (m + n + p + 1) → M) :
    circ (circ f g) h x = ∑ q ∈ allQ n p (m + n + p), qTerm rfl f g h x q := by
  rw [balavoineCircle_eq_sum_powersetCard]; simp_rw [balavoineCircle_eq_sum_powersetCard f g,
    smul_sum, smul_smul]; rw [sum_sigma', sum_sigma', sum_sigma']; refine sum_bij
    (fun s _ ↦ (complEmb rfl s.1.1.2.2 s.1.2, s.1.1.1,
      s.2.1.map (complEmb rfl s.1.1.2.2).toEmbedding, s.1.1.2.1))
    (fun s _ ↦ mem_allQ.mpr (leftQ_val s.1.1.2.2 s.1.2 s.2.2))
    (fun ⟨⟨⟨_, _, _⟩, _⟩, _, _⟩ _ ⟨⟨⟨_, _, _⟩, _⟩, _, _⟩ _ heq ↦ by
      rcases Prod.ext_iff.mp heq with ⟨h1, heq2⟩; rcases Prod.ext_iff.mp heq2 with ⟨rfl, heq3⟩
      rcases Prod.ext_iff.mp heq3 with ⟨h3, rfl⟩
      cases (complEmb rfl _).injective h1; cases Finset.map_inj.mp h3; rfl)
    (fun ⟨rg, rh, S, T⟩ hq ↦ by
      have hvq := mem_allQ.mp hq; set eTc := complEmb rfl hvq.hT
      obtain ⟨u, hu⟩ := mem_oRange (cCompl rfl hvq.hT) (mem_compl.mpr hvq.hrgT)
      rcases pull_pow eTc hu hvq.hS (fun v hv ↦ mem_oRange (cCompl rfl hvq.hT)
        (mem_compl.mpr (disjoint_left.mp hvq.hdisj hv))) with ⟨hm, hS₀⟩
      exact ⟨⟨⟨⟨rh, ⟨T, hvq.hT⟩⟩, u⟩, ⟨_, hS₀⟩⟩, by simp,
        Prod.ext hu (Prod.ext rfl (Prod.ext hm rfl))⟩)
    (fun ⟨⟨⟨rh, ⟨T, hT⟩⟩, u⟩, ⟨S₀, hS₀⟩⟩ _ ↦ ?_)
  set eTc := complEmb rfl hT; let S := S₀.map eTc.toEmbedding; let rg := eTc u
  have hvq : ValidQ n p (rg, rh, S, T) := leftQ_val hT u hS₀
  rw [qTerm_eq rfl f g h x hvq]; dsimp only [qEv]
  have hval (a : Fin (m + n + 1)) : (eTc a).val = (T.filter (· < eTc a)).card + a.val := by
    rw [← Fin.card_Iio (eTc a), ← Finset.card_filter_add_card_filter_not (· ∈ T),
      show (Iio (eTc a)).filter (· ∈ T) = T.filter (· < eTc a) by ext; simp [and_comm],
      show (Iio (eTc a)).filter (· ∉ T) = Tᶜ.filter (· < eTc a) by ext; simp [and_comm],
      card_lt_emb Tᶜ _ a]
  have hsumS : ∑ s' ∈ S, s'.val = (∑ s' ∈ S, (T.filter (· < s')).card) + ∑ a ∈ S₀, a.val := by
    dsimp only [S]; rw [sum_map, sum_map, ← sum_add_distrib]; exact sum_congr rfl fun a _ ↦ hval a
  have hsign : (-1 : ℤ) ^ ((∑ t ∈ T, t.val) + ∑ b : Fin p, b.val) * (-1 : ℤ) ^ ((∑ a ∈ S₀, a.val)
      + ∑ b : Fin n, b.val) = qSign n p S T := by rw [← pow_add, qSign]; exact pow_even (by omega)
  have hmc : S₀ᶜ.map eTc.toEmbedding = (S ∪ T)ᶜ := by
    dsimp only [S, eTc, complEmb]; rw [map_compl_emb]; ext v; simp [and_comm]
  rw [hsign]; refine congrArg (qSign n p S T • ·) (congrArg f ?_)
  set x' := update x rh (h (x ∘ insEmb hT))
  rw [show (x' ∘ eTc) ∘ insEmb hS₀ = x' ∘ insEmb hvq.hS by
    rw [Function.comp_assoc, comp_emb eTc _ _ (insert rg S) _ (Finset.map_insert _ _ _)],
    ← update_comp_eq_of_injective x' eTc.injective u _, Function.comp_assoc,
    comp_emb eTc _ _ _ _ hmc]

private lemma nest_aux {K q p : ℕ} {rg : Fin K} {U : Finset (Fin K)} (hU : U ∈ pIio rg q) (a :
    Fin (q + 1)) {T₀ : Finset (Fin (q + 1))} (hT₀ : T₀ ∈ pIio a p) : insEmb hU a ≤ rg ∧ T₀.map
    (insEmb hU).toEmbedding ∈ pIio (insEmb hU a) p ∧ T₀.map (insEmb hU).toEmbedding ⊆ U := by
  have ha : insEmb hU a ≤ rg := (mem_insert.mp (oMem (insert rg U) _ a)).elim Eq.le fun h ↦
    (mem_Iio.mp ((mpPC.mp hU).1 h)).le
  have hT := push_pow (insEmb hU) hT₀; refine ⟨ha, hT, fun v hv ↦ ?_⟩
  have hlt := lt_of_lt_of_le (mem_Iio.mp ((mpPC.mp hT).1 hv)) ha
  rcases mem_map.mp hv with ⟨b, _, rfl⟩
  exact (mem_insert.mp (oMem (insert rg U) _ b)).resolve_left fun h ↦ (h ▸ hlt).false

private lemma rightQ_val {m n p : ℕ} {rg : Fin (m + n + p + 1)} {U : Finset (Fin (m + n + p + 1))}
    (hU : U ∈ pIio rg (n + p)) (a : Fin (n + p + 1)) {T₀ : Finset (Fin (n + p + 1))}
    (hT₀ : T₀ ∈ pIio a p) : let T := T₀.map (insEmb hU).toEmbedding
    ValidQ n p (rg, insEmb hU a, U \ T, T) ∧ insEmb hU a ∈ insert rg (U \ T) := by
  intro T; rcases nest_aux hU a hT₀ with ⟨hrh, hT, hTU⟩
  have hU' := mpPC.mp hU; have hT' := mpPC.mp hT
  have hSc : (U \ T).card = n := by
    rw [card_sdiff, Finset.inter_eq_left.mpr hTU, hU'.2, hT'.2]; omega
  refine ⟨⟨mpPC.mpr ⟨sdiff_subset.trans hU'.1, hSc⟩, hT, fun hrg ↦ (lt_of_lt_of_le (mem_Iio.mp
    (hT'.1 hrg)) hrh).false, sdiff_disjoint⟩, (mem_insert.mp (oMem (insert rg U) _ a)).elim (fun
    h ↦ mem_insert.mpr (Or.inl h)) fun h ↦ mem_insert_of_mem (mem_sdiff.mpr ⟨h, fun hm ↦
    (mem_Iio.mp (hT'.1 hm)).false⟩)⟩

private lemma circle_right_Q {m n p : ℕ} (h₂ : m + (n + p) = m + n + p) (f : BC R M m) (g : BC R
    M n) (h : BC R M p) (x : Fin (m + n + p + 1) → M) : cong h₂ (circ f (circ g h)) x = ∑ q ∈
    (allQ n p (m + n + p)).filter (fun q ↦ q.2.1 ∈ insert q.1 q.2.2.1), qTerm rfl f g h x q := by
  rw [circle_congr_pow h₂]
  simp_rw [slotLM_apply h₂ f _ _ x, balavoineCircle_eq_sum_powersetCard g h, map_sum, map_zsmul,
    smul_sum, smul_smul, ← slotLM_apply h₂ f _ _ x]; rw [sum_sigma', sum_sigma', sum_sigma']
  refine sum_bij (fun s _ ↦ let T := s.2.1.map (insEmb s.1.1.2.2).toEmbedding
      (s.1.1.1, insEmb s.1.1.2.2 s.1.2, s.1.1.2.1 \ T, T))
    (fun s _ ↦ by rw [mem_filter, mem_allQ]; exact rightQ_val s.1.1.2.2 s.1.2 s.2.2)
    (fun ⟨⟨⟨_, U₁, hU₁⟩, a₁⟩, _, hT₁⟩ _ ⟨⟨⟨_, U₂, hU₂⟩, a₂⟩, _, hT₂⟩ _ heq ↦ by
      rcases Prod.ext_iff.mp heq with ⟨rfl, heq2⟩; rcases Prod.ext_iff.mp heq2 with ⟨h21, heq3⟩
      rcases Prod.ext_iff.mp heq3 with ⟨h31, h32⟩
      have hU : U₁ = U₂ := by dsimp only at h31 h32; rw [← Finset.sdiff_union_of_subset
        (nest_aux hU₁ a₁ hT₁).2.2, ← Finset.sdiff_union_of_subset (nest_aux hU₂ a₂ hT₂).2.2,
        h31, h32]
      cases hU; cases (insEmb hU₁).injective h21; cases Finset.map_inj.mp h32; rfl)
    (fun ⟨rg, rh, S, T⟩ hq ↦ by
      rcases mem_filter.mp hq with ⟨hqa, hrh_in⟩; have hvq := mem_allQ.mp hqa
      have hrh : rh ≤ rg := (mem_insert.mp hrh_in).elim Eq.le fun h ↦
        (mem_Iio.mp ((mpPC.mp hvq.hS).1 h)).le
      have hU : S ∪ T ∈ pIio rg (n + p) := mpPC.mpr ⟨union_subset (mpPC.mp hvq.hS).1 fun _ ht ↦
        mem_Iio.mp ((mpPC.mp hvq.hT).1 ht) |> fun l ↦ mem_Iio.mpr (lt_of_lt_of_le l hrh),
        by rw [card_union_of_disjoint hvq.hdisj, (mpPC.mp hvq.hS).2, (mpPC.mp hvq.hT).2]⟩
      obtain ⟨a, ha⟩ := mem_oRange (cIns hU) <| (mem_insert.mp hrh_in).elim
        (fun h ↦ mem_insert.mpr (Or.inl h)) fun h ↦ mem_insert_of_mem (Finset.mem_union_left T h)
      rcases pull_pow (insEmb hU) ha hvq.hT (fun v hv ↦ mem_oRange (cIns hU)
        (mem_insert_of_mem (Finset.mem_union_right S hv))) with ⟨hmT, hT₀⟩
      refine ⟨⟨⟨⟨rg, ⟨S ∪ T, hU⟩⟩, a⟩, ⟨_, hT₀⟩⟩, by simp, ?_⟩
      change (rg, insEmb hU a, (S ∪ T) \ _, _) = (rg, rh, S, T)
      rw [hmT, ha, Finset.union_sdiff_cancel_right hvq.hdisj])
    (fun ⟨⟨⟨rg, ⟨U, hU⟩⟩, a⟩, ⟨T₀, hT₀⟩⟩ _ ↦ ?_)
  set eIns := insEmb hU; let rh := eIns a; let T := T₀.map eIns.toEmbedding; let S := U \ T
  have hvq : ValidQ n p (rg, rh, S, T) := (rightQ_val hU a hT₀).1
  have hTU : T ⊆ U := (nest_aux hU a hT₀).2.2
  have hSU : S ∪ T = U := Finset.sdiff_union_of_subset hTU
  have hTc := (mpPC.mp hvq.hT).2; have hSc := (mpPC.mp hvq.hS).2
  rw [qTerm_eq rfl f g h x hvq]; dsimp only [qEv]
  have hbv (b : Fin (n + p + 1)) (hb : b ∈ T₀) :
      b.val = (S.filter (· < eIns b)).card + (T.filter (· < eIns b)).card := by
    rw [← card_lt_emb (insert rg U) (cIns hU) b]
    have hrg : ¬ rg < oEmb (insert rg U) (cIns hU) b := not_lt_of_ge (mem_Iio.mp ((mpPC.mp hU).1
      (hTU (mem_map_of_mem _ hb)))).le
    rw [filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h hrg]
    change (U.filter (· < eIns b)).card = _
    rw [← hSU, filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hvq.hdisj)]
  have hTs : ∑ t ∈ T, (T.filter (· < t)).card = ∑ k : Fin p, k.val := by
    have hm : univ.map (oEmb T hTc).toEmbedding = T := by simp
    rw [congrArg (fun A ↦ ∑ t ∈ A, (T.filter (· < t)).card) hm.symm, sum_map]
    exact sum_congr rfl fun k _ ↦ card_lt_emb T hTc k
  have hsT₀ : ∑ b ∈ T₀, b.val = (∑ t ∈ T, (S.filter (· < t)).card) + ∑ k : Fin p, k.val := by
    rw [← hTs, ← sum_add_distrib]; dsimp only [T]; rw [sum_map]; exact sum_congr rfl hbv
  have hps := @sum_lt_gt _ n p S T hSc hTc hvq.hdisj; have hBnp := sum_fin_add n p
  have hsU : ∑ u ∈ U, u.val = (∑ s' ∈ S, s'.val) + ∑ t ∈ T, t.val := by
    rw [← hSU, sum_union hvq.hdisj]
  have hsign : (-1 : ℤ) ^ ((∑ u ∈ U, u.val) + ∑ b : Fin (n + p), b.val) * (-1 : ℤ) ^ ((∑ b ∈ T₀,
      b.val) + ∑ b : Fin p, b.val) = qSign n p S T := by
    rw [← pow_add, qSign, hsU, hBnp, hsT₀]; exact pow_even (by omega)
  rw [hsign]; refine congrArg (qSign n p S T • ·) (congrArg f ?_)
  have hmcT : T₀ᶜ.map eIns.toEmbedding = insert rg S := by
    rw [map_compl_emb]; ext v; simp only [mem_sdiff, mem_insert, S]
    exact ⟨fun ⟨h, hn⟩ ↦ h.imp id fun hu ↦ ⟨hu, hn⟩, fun h ↦ h.elim
      (fun hr ↦ ⟨Or.inl hr, by rw [hr]; exact hvq.hrgT⟩) fun ⟨hu, hn⟩ ↦ ⟨Or.inr hu, hn⟩⟩
  rw [show (x ∘ eIns) ∘ insEmb hT₀ = x ∘ insEmb hvq.hT by
    rw [Function.comp_assoc, comp_emb eIns _ _ (insert rh T) _ (Finset.map_insert _ _ _)]]
  set H := h (x ∘ insEmb hvq.hT)
  rw [show update (x ∘ eIns) a H ∘ complEmb rfl hT₀ = update x rh H ∘ insEmb hvq.hS by
    rw [← update_comp_eq_of_injective x eIns.injective a H, Function.comp_assoc,
      comp_emb eIns _ _ _ _ hmcT]]
  ext k; rw [Function.comp_apply, Function.comp_apply, emb_congr _ (cComplU rfl hvq)
    (congrArg compl hSU.symm)]; set v := oEmb (S ∪ T)ᶜ (cComplU rfl hvq) k
  by_cases hv : v = rg
  · simp [hv]
  · have hne : v ≠ eIns a := fun hvrh ↦ (mem_insert.mp (oMem (insert rg U) _ a)).elim
      (fun h ↦ hv (hvrh.trans h)) fun hrhU ↦ by
        rw [← hvrh, ← hSU] at hrhU; exact mem_compl.mp (oMem _ _ k) hrhU
    simp [rh, update_of_ne hv, update_of_ne hne]

private lemma circle_sub_Q {m n p N : ℕ} (h₁ : m + n + p = N) (h₂ : m + (n + p) = N) (f : BC R M
    m) (g : BC R M n) (h : BC R M p) (x : Fin (N + 1) → M) : cong h₁ (circ (circ f g) h) x - cong
    h₂ (circ f (circ g h)) x = ∑ q ∈ (allQ n p N).filter (fun q ↦ q.2.1 ∉ insert q.1 q.2.2.1),
    qTerm h₁ f g h x q := by
  subst h₁; rw [balavoineCochainCongr_refl, circle_left_Q, circle_right_Q h₂,
    ← Finset.sum_filter_add_sum_filter_not (allQ n p (m + n + p))
      (fun q ↦ q.2.1 ∈ insert q.1 q.2.2.1)]; abel

private lemma swapQ_mem {n p N : ℕ} {q : Quad N} (hq : q ∈ (allQ p n N).filter fun q ↦ q.2.1 ∉
    insert q.1 q.2.2.1) : (q.2.1, q.1, q.2.2.2, q.2.2.1) ∈ (allQ n p N).filter fun q ↦ q.2.1 ∉
    insert q.1 q.2.2.1 := by
  rcases q with ⟨rh, rg, T, S⟩; rcases mem_filter.mp hq with ⟨hqa, hnot⟩
  have hvq := mem_allQ.mp hqa; rw [mem_filter, mem_allQ]
  exact ⟨⟨hvq.hT, hvq.hS, fun hm ↦ hnot (mem_insert_of_mem hm), hvq.hdisj.symm⟩, fun hm ↦
    (mem_insert.mp hm).elim (fun h ↦ hnot (mem_insert.mpr (Or.inl h.symm))) hvq.hrgT⟩

/-- Graded right pre-Lie identity for Balavoine's circle product. -/
theorem balavoineCircle_preLie {m n p : ℕ} (f : BalavoineCochain R M m) (g : BalavoineCochain R M
    n) (h : BalavoineCochain R M p) : balavoineCircle (balavoineCircle f g) h -
    balavoineCochainCongr (Nat.add_assoc m n p).symm (balavoineCircle f (balavoineCircle g h)) =
    (-1 : ℤ) ^ (n * p) • (balavoineCochainCongr (Nat.add_right_comm m p n) (balavoineCircle
    (balavoineCircle f h) g) - balavoineCochainCongr (by omega) (balavoineCircle f
    (balavoineCircle h g))) := by
  ext x; simp only [sub_apply, smul_apply]
  have hL := circle_sub_Q rfl (Nat.add_assoc m n p).symm f g h x
  rw [balavoineCochainCongr_refl] at hL
  rw [hL, circle_sub_Q (Nat.add_right_comm m p n) (by omega) f h g x, smul_sum]; symm
  refine sum_bij (fun q _ ↦ (q.2.1, q.1, q.2.2.2, q.2.2.1)) (fun _ hq ↦ swapQ_mem hq)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ heq ↦ by
      rcases Prod.ext_iff.mp heq with ⟨rfl, heq2⟩; rcases Prod.ext_iff.mp heq2 with ⟨rfl, heq3⟩
      rcases Prod.ext_iff.mp heq3 with ⟨rfl, rfl⟩; rfl)
    (fun ⟨rg, rh, S, T⟩ hq ↦ ⟨(rh, rg, T, S), swapQ_mem hq, rfl⟩) (fun ⟨rh, rg, T, S⟩ hq ↦ ?_)
  rcases mem_filter.mp hq with ⟨hqa, hnot⟩
  have hvq : ValidQ p n (rh, rg, T, S) := mem_allQ.mp hqa
  have hne : rg ≠ rh := fun heq ↦ hnot (mem_insert.mpr (Or.inl heq))
  have hrh_out : rh ∉ insert rg S :=
    fun hm ↦ (mem_insert.mp hm).elim (fun h ↦ hne h.symm) hvq.hrgT
  have hvq' : ValidQ n p (rg, rh, S, T) :=
    ⟨hvq.hT, hvq.hS, fun hm ↦ hnot (mem_insert_of_mem hm), hvq.hdisj.symm⟩
  rw [qTerm_eq _ f h g x hvq, qTerm_eq _ f g h x hvq']; dsimp only [qEv]; rw [smul_smul]
  have hps := @sum_lt_gt _ n p S T (mpPC.mp hvq'.hS).2 (mpPC.mp hvq'.hT).2 hvq'.hdisj
  have hsign : (-1 : ℤ) ^ (n * p) * qSign p n T S = qSign n p S T := by
    rw [qSign, qSign, ← pow_add]; exact pow_even (by omega)
  rw [hsign]; refine congrArg (qSign n p S T • ·) (congrArg f ?_)
  have hH : update x rg (g (x ∘ insEmb hvq.hT)) ∘ insEmb hvq.hS = x ∘ insEmb hvq.hS :=
    update_comp_eq_of_forall_ne x _ fun b hb ↦ hnot (hb ▸ oMem (insert rh T) _ b)
  have hG : update x rh (h (x ∘ insEmb hvq.hS)) ∘ insEmb hvq.hT = x ∘ insEmb hvq.hT :=
    update_comp_eq_of_forall_ne x _ fun b hb ↦ hrh_out (hb ▸ oMem (insert rg S) _ b)
  rw [hH, hG, update_comm hne, emb_congr _ _ (congrArg compl (union_comm T S))]

/-- Balavoine's graded Lie bracket `[f, g] = f ∘ g - (-1)^(m * n) (g ∘ f)` on shifted cochains. -/
def balavoineBracket {m n : ℕ} :
    BalavoineCochain R M m →ₗ[R] BalavoineCochain R M n →ₗ[R] BalavoineCochain R M (m + n) :=
  LinearMap.mk₂ R (fun f g ↦ circ f g - (-1 : ℤ) ^ (m * n) • cong (Nat.add_comm n m) (circ g f))
    (fun _ _ _ ↦ by simp [sub_add_sub_comm, smul_add])
    (fun c _ _ ↦ by simp [smul_sub, smul_comm ((-1 : ℤ) ^ (m * n)) c])
    (fun _ _ _ ↦ by simp [sub_add_sub_comm, smul_add])
    (fun c _ _ ↦ by simp [smul_sub, smul_comm ((-1 : ℤ) ^ (m * n)) c])

theorem balavoineBracket_def {m n : ℕ} (f : BalavoineCochain R M m) (g : BalavoineCochain R M n) :
    balavoineBracket f g = balavoineCircle f g - (-1 : ℤ) ^ (m * n) •
      balavoineCochainCongr (Nat.add_comm n m) (balavoineCircle g f) := by rfl

@[simp, grind =] theorem balavoineBracket_apply {m n : ℕ} (f : BalavoineCochain R M m)
    (g : BalavoineCochain R M n) (x : Fin (m + n + 1) → M) :
    balavoineBracket f g x = balavoineCircle f g x - (-1 : ℤ) ^ (m * n) •
      balavoineCircle g f (fun i ↦ x (Fin.cast (by omega) i)) := by rfl

private abbrev brk := @balavoineBracket R M _ _ _

private abbrev bDef := @balavoineBracket_def R M _ _ _

private abbrev cTr := @balavoineCochainCongr_trans R M _ _ _

private lemma circle_sub_brk {m n p : ℕ} (f : BC R M m) (g : BC R M n) (h : BC R M p) : circ
    (circ f g) h - (-1 : ℤ) ^ (n * p) • cong (Nat.add_right_comm m p n) (circ (circ f h) g) =
    cong (Nat.add_assoc m n p).symm (circ f (brk g h)) := by
  have cR {a b : ℕ} (hab : a = b) (x : BC R M a) :
      circ f (cong hab x) = cong (congrArg (m + ·) hab) (circ f x) := by subst hab; simp
  have hp := balavoineCircle_preLie f g h; rw [smul_sub] at hp
  rw [bDef, map_sub, map_zsmul, cR, map_sub, map_zsmul, cTr]
  exact sub_eq_of_eq_add (by rw [eq_add_of_sub_eq hp]; abel)

/-- Graded skew-symmetry of Balavoine's bracket. -/
theorem balavoineBracket_swap {m n : ℕ} (f : BalavoineCochain R M m) (g : BalavoineCochain R M n)
    : balavoineBracket g f = -((-1 : ℤ) ^ (m * n) • balavoineCochainCongr (Nat.add_comm m n)
    (balavoineBracket f g)) := by
  rw [bDef, bDef, map_sub, map_zsmul, cTr, balavoineCochainCongr_refl, smul_sub, smul_smul,
    ← pow_add, Nat.mul_comm n m, show (-1 : ℤ) ^ (m * n + m * n) = 1 by
      rw [← two_mul, pow_mul]; norm_num, one_smul, neg_sub]

private lemma congr_sub_brk {a b c N : ℕ} (h₁ : a + b + c = N) (h₂ : a + c + b = N) (h₃ : a + (b
    + c) = N) (x : BC R M a) (y : BC R M b) (z : BC R M c) : cong h₁ (circ (circ x y) z) - (-1 :
    ℤ) ^ (b * c) • cong h₂ (circ (circ x z) y) = cong h₃ (circ x (brk y z)) := by
  simpa only [map_sub, map_zsmul, cTr] using congrArg (cong h₁) (circle_sub_brk x y z)

/-- Graded Jacobi identity (left Leibniz derivation form) for Balavoine's bracket. -/
theorem balavoineBracket_jacobi {m n p : ℕ} (f : BalavoineCochain R M m) (g : BalavoineCochain R
    M n) (h : BalavoineCochain R M p) : balavoineCochainCongr (Nat.add_assoc m n p).symm
    (balavoineBracket f (balavoineBracket g h)) = balavoineBracket (balavoineBracket f g) h + (-1
    : ℤ) ^ (m * n) • balavoineCochainCongr (by omega) (balavoineBracket g (balavoineBracket f h))
    := by
  have cL {a b c : ℕ} (hm : a = b) (x : BC R M a) (y : BC R M c) :
      circ (cong hm x) y = cong (congrArg (· + c) hm) (circ x y) := by subst hm; simp
  rw [bDef f (brk g h), bDef (brk f g) h, bDef g (brk f h)]; simp only [map_sub, map_zsmul, cTr]
  rw [← circle_sub_brk f g h, ← congr_sub_brk (by omega) (by omega) (by omega) g f h, ←
    congr_sub_brk (by omega) (by omega) (by omega) h f g]
  simp only [bDef, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, cL, cTr,
    smul_sub, smul_smul, ← pow_add]
  rw [pow_even (a := m * n + n * (m + p)) (b := n * p) (by ring_nf; omega),
    show (-1 : ℤ) ^ (m * (n + p)) = (-1 : ℤ) ^ (m * n + m * p) by ring_nf,
    pow_even (a := m * n + (n * (m + p) + m * p)) (b := (m + n) * p) (by ring_nf; omega),
    show (-1 : ℤ) ^ (m * (n + p) + n * p) = (-1 : ℤ) ^ ((m + n) * p + m * n) by ring_nf]; abel

/-- Cyclic Koszul form of the graded Jacobi identity for Balavoine's bracket. -/
theorem balavoineBracket_jacobi_cyclic {m n p : ℕ} (f : BalavoineCochain R M m) (g :
    BalavoineCochain R M n) (h : BalavoineCochain R M p) : (-1 : ℤ) ^ (m * p) •
    balavoineCochainCongr (Nat.add_assoc m n p).symm (balavoineBracket f (balavoineBracket g h))
    + (-1 : ℤ) ^ (m * n) • balavoineCochainCongr (by omega) (balavoineBracket g (balavoineBracket
    h f)) + (-1 : ℤ) ^ (n * p) • balavoineCochainCongr (by omega) (balavoineBracket h
    (balavoineBracket f g)) = 0 := by
  have bR {a b c : ℕ} (hn : b = c) (x : BC R M a) (y : BC R M b) :
      brk x (cong hn y) = cong (congrArg (a + ·) hn) (brk x y) := by subst hn; simp
  rw [balavoineBracket_jacobi f g h, balavoineBracket_swap h (brk f g), balavoineBracket_swap h f]
  simp only [map_neg, map_zsmul, bR, cTr, smul_add, smul_neg, smul_smul, ← pow_add]
  rw [pow_even (a := m * p + p * (m + n)) (b := n * p) (by ring_nf; omega), pow_even (a := m * p
    + (m * n + p * m)) (b := m * n) (by ring_nf; omega)]; abel

private lemma brk_self_1 (μ : BC R M 1) : brk μ μ = (2 : ℤ) • circ μ μ := by
  rw [bDef, show Nat.add_comm 1 1 = rfl from rfl, balavoineCochainCongr_refl]; simp [two_zsmul]

/-- Canonical `R`-linear equivalence between `R`-bilinear maps on `M` and degree-`1` cochains. -/
def bilinearEquivCochainOne : (M →ₗ[R] M →ₗ[R] M) ≃ₗ[R] BalavoineCochain R M 1 where
  toFun B :=
    { toFun := fun v ↦ B (v 0) (v 1)
      map_update_add' := fun {d} _ i _ _ ↦ by
        rcases Subsingleton.elim d (instDecidableEqFin 2) with rfl; fin_cases i <;> simp
      map_update_smul' := fun {d} _ i _ _ ↦ by
        rcases Subsingleton.elim d (instDecidableEqFin 2) with rfl; fin_cases i <;> simp }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun μ :=
    have u0 (a b c : M) : update ![a, b] 0 c = ![c, b] := by ext i; fin_cases i <;> rfl
    have u1 (a b c : M) : update ![a, b] 1 c = ![a, c] := by ext i; fin_cases i <;> rfl
    LinearMap.mk₂ R (fun x y ↦ μ ![x, y])
      (fun x₁ x₂ y ↦ by rw [← u0 x₁ y (x₁ + x₂), μ.map_update_add, u0, u0])
      (fun c x y ↦ by rw [← u0 x y (c • x), μ.map_update_smul, u0, RingHom.id_apply])
      (fun x y₁ y₂ ↦ by rw [← u1 x y₁ (y₁ + y₂), μ.map_update_add, u1, u1])
      (fun c x y ↦ by rw [← u1 x y (c • y), μ.map_update_smul, u1, RingHom.id_apply])
  left_inv _ := by ext; rfl
  right_inv μ := by ext v; exact congrArg μ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

@[simp, grind =] theorem bilinearEquivCochainOne_apply (B : M →ₗ[R] M →ₗ[R] M) (v : Fin 2 → M) :
    bilinearEquivCochainOne B v = B (v 0) (v 1) := by rfl

@[simp, grind =] theorem bilinearEquivCochainOne_symm_apply (μ : BalavoineCochain R M 1)
    (x y : M) : bilinearEquivCochainOne.symm μ x y = μ ![x, y] := by rfl

theorem balavoineBracket_self_one_apply (μ : BalavoineCochain R M 1) (x y z : M) :
    balavoineBracket μ μ ![x, y, z] =
      (2 : ℤ) • (μ ![μ ![x, y], z] - μ ![x, μ ![y, z]] + μ ![y, μ ![x, z]]) := by
  rw [brk_self_1, smul_apply, balavoineCircle_one_one_apply]

theorem balavoineCircle_self_eq_zero_iff_leibniz (B : M →ₗ[R] M →ₗ[R] M) :
    balavoineCircle (bilinearEquivCochainOne B) (bilinearEquivCochainOne B) = 0 ↔
      ∀ x y z : M, B x (B y z) = B (B x y) z + B y (B x z) := by
  refine ⟨fun h x y z ↦ sub_eq_zero.mp ?_, fun h ↦ by ext v; rw [show v = ![v 0, v 1, v 2] by
      ext i; fin_cases i <;> rfl, balavoineCircle_one_one_apply]; simp [h (v 0) (v 1) (v 2)]⟩
  have hx := DFunLike.congr_fun h ![x, y, z]
  rw [balavoineCircle_one_one_apply] at hx
  simp only [bilinearEquivCochainOne_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_apply] at hx
  rw [← neg_zero, ← hx]; abel

theorem balavoineBracket_self_eq_zero_iff_leibniz [NoZeroSMulDivisors ℤ M] (B : M →ₗ[R] M →ₗ[R]
    M) : balavoineBracket (bilinearEquivCochainOne B) (bilinearEquivCochainOne B) = 0 ↔ ∀ x y z :
    M, B x (B y z) = B (B x y) z + B y (B x z) := by
  rw [brk_self_1, smul_eq_zero, or_iff_right (by decide : (2 : ℤ) ≠ 0),
    balavoineCircle_self_eq_zero_iff_leibniz]

theorem balavoineBracket_self_eq_zero_iff_leibniz_of_invertible_two [Invertible (2 : R)]
    (B : M →ₗ[R] M →ₗ[R] M) :
    balavoineBracket (bilinearEquivCochainOne B) (bilinearEquivCochainOne B) = 0 ↔
      ∀ x y z : M, B x (B y z) = B (B x y) z + B y (B x z) := by
  rw [← balavoineCircle_self_eq_zero_iff_leibniz]
  have h2 : balavoineBracket (bilinearEquivCochainOne B) (bilinearEquivCochainOne B) = (2 : R) •
      balavoineCircle (bilinearEquivCochainOne B) (bilinearEquivCochainOne B) := by
    ext; rw [brk_self_1]; simp [two_smul]
  exact h2 ▸ ⟨fun h ↦ by simpa [invOf_smul_smul] using congrArg (⅟(2 : R) • ·) h,
    fun h ↦ by simp [h]⟩
end CircleProduct
/-- Bijection between left Leibniz brackets on `M` and degree-`1` Maurer–Cartan elements. -/
def leftLeibnizAlgebraEquivMaurerCartan (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M]
    [Module R M] [NoZeroSMulDivisors ℤ M] : { B : M →ₗ[R] M →ₗ[R] M // ∀ x y z : M, B x (B y z) =
    B (B x y) z + B y (B x z) } ≃ { μ : BalavoineCochain R M 1 // balavoineBracket μ μ = 0 }
    where
  toFun B := ⟨bilinearEquivCochainOne B.1, (balavoineBracket_self_eq_zero_iff_leibniz B.1).mpr B.2⟩
  invFun μ := ⟨bilinearEquivCochainOne.symm μ.1,
    (balavoineBracket_self_eq_zero_iff_leibniz _).mp (by simpa using μ.2)⟩
  left_inv B := Subtype.ext (bilinearEquivCochainOne.symm_apply_apply B.1)
  right_inv μ := Subtype.ext (bilinearEquivCochainOne.apply_symm_apply μ.1)

@[simp] theorem leftLeibnizAlgebraEquivMaurerCartan_apply_coe {R : Type u} {M : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] [NoZeroSMulDivisors ℤ M]
    (B : { B : M →ₗ[R] M →ₗ[R] M // ∀ x y z : M, B x (B y z) = B (B x y) z + B y (B x z) }) :
    (leftLeibnizAlgebraEquivMaurerCartan R M B).1 = bilinearEquivCochainOne B.1 := by rfl

@[simp] theorem leftLeibnizAlgebraEquivMaurerCartan_symm_apply_coe {R : Type u} {M : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] [NoZeroSMulDivisors ℤ M]
    (μ : { μ : BalavoineCochain R M 1 // balavoineBracket μ μ = 0 }) :
    ((leftLeibnizAlgebraEquivMaurerCartan R M).symm μ).1 =
      bilinearEquivCochainOne.symm μ.1 := by rfl

/-- Canonical degree-`1` Maurer–Cartan element attached to any left Leibniz `R`-algebra `L`. -/
def maurerCartanOfAlgebra (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] : { μ : BalavoineCochain R L 1 // balavoineBracket μ μ = 0 } :=
  ⟨bilinearEquivCochainOne (bracketBil R L), by rw [brk_self_1,
    (balavoineCircle_self_eq_zero_iff_leibniz _).mpr LeftLeibnizRing.leibniz_lie, smul_zero]⟩

private def prodBil {R : Type u} [CommRing R] (a b : R) : BalavoineCochain R (R × R) 1 :=
  bilinearEquivCochainOne <| LinearMap.mk₂ R (fun x y ↦ (a * (x.1 * y.2), b * (x.1 * y.2)))
    (fun _ _ _ ↦ by ext <;> (simp; ring)) (fun _ _ _ ↦ by ext <;> (simp; ring))
    (fun _ _ _ ↦ by ext <;> (simp; ring)) (fun _ _ _ ↦ by ext <;> (simp; ring))

/-- Non-Lie cyclic left Leibniz degree-`1` cochain `((x₁, x₂), (y₁, y₂)) ↦ (0, x₁ * y₂)`. -/
def cyclicMaurerCartanCochain (R : Type u) [CommRing R] :
    BalavoineCochain R (R × R) 1 := prodBil 0 1

theorem cyclicMaurerCartanCochain_spec {R : Type u} [CommRing R] [Nontrivial R] :
    cyclicMaurerCartanCochain R ≠ 0 ∧ balavoineCircle (cyclicMaurerCartanCochain R)
    (cyclicMaurerCartanCochain R) = 0 ∧ balavoineBracket (cyclicMaurerCartanCochain R)
    (cyclicMaurerCartanCochain R) = 0 := by
  have hc : balavoineCircle (cyclicMaurerCartanCochain R) (cyclicMaurerCartanCochain R) = 0 :=
    (balavoineCircle_self_eq_zero_iff_leibniz _).mpr fun _ _ _ ↦ by ext <;> simp [mul_left_comm]
  refine ⟨fun h0 ↦ ?_, hc, by rw [brk_self_1, hc, smul_zero]⟩
  simpa [cyclicMaurerCartanCochain, prodBil] using
    congrArg Prod.snd (DFunLike.congr_fun h0 ![(1, 0), (0, 1)])

/-- Non-Maurer–Cartan degree-`1` cochain on `R × R`: `((x₁, x₂), (y₁, y₂)) ↦ (x₁ * y₂, 0)`. -/
def nonMaurerCartanCochain (R : Type u) [CommRing R] :
    BalavoineCochain R (R × R) 1 := prodBil 1 0

theorem nonMaurerCartanCochain_spec {R : Type u} [CommRing R] [Nontrivial R] : balavoineCircle
    (nonMaurerCartanCochain R) (nonMaurerCartanCochain R) ≠ 0 ∧ ((2 : R) ≠ 0 → balavoineBracket
    (nonMaurerCartanCochain R) (nonMaurerCartanCochain R) ≠ 0) := by
  refine ⟨fun h0 ↦ ?_, fun h2 h0 ↦ h2 ?_⟩
  · have he := congrArg Prod.fst (DFunLike.congr_fun h0 ![(1, 0), (0, 1), (0, 1)])
    rw [balavoineCircle_one_one_apply] at he; simp [nonMaurerCartanCochain, prodBil] at he
  · have he := congrArg Prod.fst (DFunLike.congr_fun h0 ![(1, 0), (0, 1), (0, 1)])
    rw [balavoineBracket_self_one_apply] at he
    simpa [nonMaurerCartanCochain, prodBil, ← two_mul] using he
end LeftLeibnizAlgebra
