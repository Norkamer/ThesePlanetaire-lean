/-
Copyright (c) 2026 Lionel GRENET (Norkamer).
Released under the MIT license as described in the file LICENSE at the repository root.
SPDX-License-Identifier: MIT

  ThesePlanetaire/SymmetricClub.lean

  Portée : (1) dans un jeu symétrique dont le profil `M` croît à partir du rang `m`, la rétention
  d'un noyau équivaut à `0 ≤ M (|N| − 1)`, et le plus petit équilibre qui contient un noyau
  retenu d'au moins `m + 1` membres est l'adhésion complète. (2) Un club symétrique qui verse
  `w (|X|)` à chaque membre et prélève `b (|X|)` sur chaque non-membre : financement frontalier
  ⟺ solde positif à chaque coalition ; au plein, le solde vaut `− |V| · w (|V|)` ; un versement
  positif au plein n'est financé par la frontière dans aucun club à primes positives. (3) Trois
  imputations des mêmes flux (au membre, en prime seule, en pénalité seule) donnent le même gain
  d'adhérer.
  Nature : corollaires élémentaires de `BasinTarski` et de `ClubFinancing`.
  Hors : tout calibrage numérique ; toute dynamique autre que celle de `BasinTarski`.
-/

import ThesePlanetaire.BasinTarski
import ThesePlanetaire.ClubFinancing

namespace SymmetricClub

open AdhesionGame BasinTarski ClubFinancing
open AdhesionSafety (finOf mem_finOf)

variable {V : Type*}
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-! ### §1. Du noyau retenu à l'adhésion complète -/

omit [IsStrictOrderedRing 𝕜] in
/-- Dans un jeu symétrique, un noyau non vide fini est retenu ssi `0 ≤ M (|N| − 1)`. -/
theorem retained_iff [Finite V] {M : ℕ → 𝕜} {N : Set V} (hne : N.Nonempty) :
    N ⊆ brSet (symGain M) N ↔ 0 ≤ M (N.ncard - 1) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hne
    have := h hi
    change 0 ≤ M (N \ {i}).ncard at this
    rwa [Set.ncard_sdiff_singleton_of_mem hi] at this
  · intro h0 i hi
    change 0 ≤ M (N \ {i}).ncard
    rwa [Set.ncard_sdiff_singleton_of_mem hi]

omit [IsStrictOrderedRing 𝕜] in
/-- Au-dessus d'un noyau retenu d'au moins `m + 1` membres, tout pays veut adhérer. -/
theorem brSet_univ_above [Finite V] {M : ℕ → 𝕜} {m : ℕ} (hM : MonotoneOn M (Set.Ici m))
    {N : Set V} (hN : m + 1 ≤ N.ncard) (h0 : 0 ≤ M (N.ncard - 1)) {X : Set V} (hNX : N ⊆ X) :
    brSet (symGain M) X = Set.univ := by
  ext i
  simp only [Set.mem_univ, iff_true]
  change 0 ≤ M (X \ {i}).ncard
  have h1 : N.ncard ≤ X.ncard := Set.ncard_le_ncard hNX
  have h2 : X.ncard - 1 ≤ (X \ {i}).ncard := Set.pred_ncard_le_ncard_sdiff_singleton X i
  have ha : m ≤ N.ncard - 1 := by omega
  have hb : N.ncard - 1 ≤ (X \ {i}).ncard := by omega
  exact h0.trans (hM ha (le_trans ha hb) hb)

omit [IsStrictOrderedRing 𝕜] in
/-- ★ **Le bassin d'un noyau retenu est l'adhésion complète.** Sous les hypothèses de
`sym_mono_above` et la rétention du noyau, le plus petit équilibre contenant `N` est `univ`. -/
theorem basin_lfp_univ [Finite V] {M : ℕ → 𝕜} {m : ℕ} (hM : MonotoneOn M (Set.Ici m))
    {N : Set V} (hN : m + 1 ≤ N.ncard) (hret : N ⊆ brSet (symGain M) N) :
    (basinOp (symGain M) N (sym_mono_above hM hN)).lfp = Set.univ := by
  have hne : N.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have h0 := (retained_iff hne).1 hret
  obtain ⟨hnash, hNl⟩ := (basin_lfp_least (sym_mono_above hM hN) hret).1
  rw [isNash_iff_fixed] at hnash
  rw [← hnash]
  exact brSet_univ_above hM hN h0 hNl

/-! ### §2. Un club qui verse aux membres ce que prélèvent les non-membres -/

/-- Club symétrique : gain propre `c (|S|)`, versement `w (|X|)` à chaque membre de `X`,
prélèvement `b (|X|)` sur chaque non-membre de `X`. -/
noncomputable def levyClub (c w b : ℕ → 𝕜) : Club 𝕜 V where
  intr := fun _ S => c S.ncard
  prem := fun _ X => w X.ncard
  drain := fun _ X => b X.ncard

variable [Fintype V] [DecidableEq V]

omit [IsStrictOrderedRing 𝕜] in
/-- ★ Financement frontalier ⟺ solde du prélèvement positif à chaque coalition. -/
theorem levy_financed_iff (c w b : ℕ → 𝕜) :
    BorderFinanced (levyClub c w b : Club 𝕜 V) ↔
      ∀ X : Set V, ((finOf X).card : 𝕜) * w X.ncard ≤ ((finOf X)ᶜ.card : 𝕜) * b X.ncard := by
  unfold BorderFinanced levyClub
  simp only [Finset.sum_const, nsmul_eq_mul]

/-- ★ Un versement positif au plein n'est financé par la frontière dans aucun club à primes
positives (contraposée de `border_premium_vanishes`). -/
theorem not_financed_of_pos {C : Club 𝕜 V} (h0 : ∀ i X, 0 ≤ C.prem i X) {i : V}
    (hi : 0 < C.prem i Set.univ) : ¬ BorderFinanced C := fun hB => by
  simp [border_premium_vanishes hB h0 i] at hi

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Au plein, le solde du prélèvement vaut `− |V| · w (|V|)`. -/
theorem levy_balance_univ (w b : ℕ → 𝕜) :
    ((finOf (Set.univ : Set V))ᶜ.card : 𝕜) * b (Set.univ : Set V).ncard
        - ((finOf (Set.univ : Set V)).card : 𝕜) * w (Set.univ : Set V).ncard
      = - (Fintype.card V : 𝕜) * w (Fintype.card V) := by
  have hf : finOf (Set.univ : Set V) = Finset.univ :=
    Finset.eq_univ_of_forall fun _ => mem_finOf.mpr trivial
  rw [hf, Finset.compl_univ, Finset.card_empty, Finset.card_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  push_cast
  ring

/-! ### §3. Trois imputations, un même gain -/

omit [Fintype V] [DecidableEq V] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- ★ Imputer les flux au membre (versement et prélèvement évité), en prime seule, ou en
pénalité seule donne le même gain d'adhérer face à tout `S` qui ne contient pas `i`. -/
theorem three_bookings [Finite V] (c w b : ℕ → 𝕜) (i : V) {S : Set V} (hi : i ∉ S) :
    (levyClub c w b : Club 𝕜 V).gain i S
        = (levyClub c (fun k => w k + b (k - 1)) (fun _ => 0) : Club 𝕜 V).gain i S ∧
      (levyClub c w b : Club 𝕜 V).gain i S
        = (levyClub c (fun _ => 0) (fun k => w (k + 1) + b k) : Club 𝕜 V).gain i S := by
  have h : (insert i S).ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hi
  simp only [Club.gain, levyClub, h, Nat.add_sub_cancel]
  constructor <;> ring

end SymmetricClub
