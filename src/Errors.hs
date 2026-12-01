module Errors where
import Syntax
--------------------------------------------------------------------------------
-- Type errors
--
-- Probably ought to live somewhere else
--------------------------------------------------------------------------------

data Error where
  ErrContextDefn :: QName -> Error -> Error
  ErrContextType :: Ty -> Error -> Error
  ErrContextTerm :: Term s -> Error -> Error
  ErrContextPred :: Pred -> Error -> Error
  ErrContextOther :: String -> Error -> Error
  ErrContextTyEq :: Ty -> Ty -> Error -> Error
  ErrTypeMismatch :: Ty -> Ty -> Ty -> Ty -> Error
  ErrPredMismatch :: Ty -> Ty -> Pred -> Pred -> Error
  ErrTypeMismatchFD :: Pred -> Error
  ErrTypeMismatchPred :: Pred -> Ty -> Ty -> Error
  ErrKindMismatch :: Kind -> Kind -> Error
  ErrNotEntailed :: [(Pred, [Pred])] -> Error
  ErrTypeDesugaring :: Ty -> Error
  ErrInfixDesugaring :: InfixDesugaringError ->
                          [EInfixToken s] ->
                          Error
  ErrPredUnsatisfiable :: Pred -> UnsatisfiableError -> Error
  ErrUnboundVar :: QName -> Error
  ErrUnboundTyVar :: QName -> Error
  ErrDuplicateDefinition :: QName -> Error
  ErrOther :: String -> Error

data InfixDesugaringError where
  AmbiguousPrecedenceError :: EOp -> EOp -> InfixDesugaringError
  IllegalApplyTypeToAny :: Ty ->
                             (AppTerm s) ->
                             InfixDesugaringError
  IllegalApplyOpToTypeUnary :: EOp -> Ty -> InfixDesugaringError
  IllegalApplyOpToTypeBinary :: EOp ->
                                  (AppTerm s) ->
                                  (AppTerm s) ->
                                  InfixDesugaringError
  NotEnoughArguments :: EOp ->
                          Int ->
                          [AppTerm s] ->
                          InfixDesugaringError
  OtherInfixResolutionError :: String -> InfixDesugaringError

data UnificationError =
    TypesDon'tUnify Ty Ty
  | PredsDon'tUnify Pred Pred
  | Unproductive
  | UErrOther String

data UnsatisfiableError =
    LeqConcrete [String] [String]
  | PlusConcrete [String]
