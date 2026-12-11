import Wallet.SigHash.Sign
import Wallet.SigHash.Extract
import Wallet.SigHash.Binding
import Wallet.SigHash.Rom
import Wallet.SigHash.Game

/-! Axiom footprint of this module group (expected: propext, Classical.choice, Quot.sound).
  The round-3 statements `sigHash_binds_seeds_fee`, `seedSig_inj`, `seedsSig_inj`, `differ_gives_collision`,
  `spend_binding` and the predicate `HashCollision` were DELETED (`HashCollision` is a true
  proposition, `.leaf (.atom 0)` vs `.digest (hashNoun (.atom 0))`, so they were vacuous / trivial).
  spend binding: kernel half `extract_sound` (explicit sponge-collision extractor); ROM shape `Game.spend_binding'`
  (sponge = lazy random oracle via `cachingOracle`).  `Rom.*` is a cache-less generic bound (labelled in Rom.lean). -/

#print axioms Wallet.SigHash.hashable_hash_based
#print axioms Wallet.SigHash.shownDigest_based
#print axioms Wallet.SigHash.signSpend_signs_shown
#print axioms Wallet.SigHash.noteDataHashable_inj
#print axioms Wallet.SigHash.hashWith_run
#print axioms Wallet.SigHash.ext_sound
#print axioms Wallet.SigHash.calls_canonical
#print axioms Wallet.SigHash.extract_sound
#print axioms Wallet.SigHash.extract_self
#print axioms Wallet.SigHash.spend1SignatureDigest_empty_isSome
#print axioms Wallet.SigHash.Rom.game_success_log_collision
#print axioms Wallet.SigHash.Rom.collision_probability
#print axioms Wallet.SigHash.Game.hashO_cache
#print axioms Wallet.SigHash.Game.win_collision
#print axioms Wallet.SigHash.Game.spend_binding'
#print axioms Wallet.SigHash.Game.sigHash_real
